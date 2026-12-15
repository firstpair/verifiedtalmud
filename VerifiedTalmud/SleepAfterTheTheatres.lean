import VerifiedTalmud.Catalog
/-! 18b:17–18. The first flag marks keeping away from the seat of scoffers, the second meditating in the Torah day and night. Avoiding the theatres is not enough; one who then indulges in sleep lacks the second. He did not walk, stand or sit with the wicked: one clause each, three in all. Rav Shmuel bar Naḥmani reports the reading from Rabbi Yonatan. -/
namespace Talmud.SleepAfterTheTheatres
open Catalog

def paragraph17 : List String := ["שמא", "יאמר", "אדם", "הואיל", "ולא", "הלכתי", "לטרטיאות", "ולקרקסיאות", "ולא", "עמדתי", "בקנגיון", "אלך", "ואתגרה", "בשינה", "ת\"ל", "ובתורתו", "יהגה", "יומם", "ולילה"]
def paragraph18 : List String := ["אמר", "רב", "שמואל", "בר", "נחמני", "א\"ר", "יונתן", "אשרי", "האיש", "אשר", "לא", "הלך", "בעצת", "רשעים", "זה"]

def words : List String := paragraph17 ++ paragraph18
abbrev happy (avoidedScoffers studiesTorah : Bool) : Bool := avoidedScoffers && studiesTorah
abbrev verseClauses (walked stood sat : Nat) : Nat := walked + stood + sat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 20).take 4 = ["רב", "שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 25).take 1 = ["יונתן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 11).take 3 = ["אלך", "ואתגרה", "בשינה"]) ∧
    (happy true s = s ∧ happy false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 26).take 8 = ["אשרי", "האיש", "אשר", "לא", "הלך", "בעצת", "רשעים", "זה"]) ∧
    (n = verseClauses 1 1 1 → n = 3) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  rfl

end Talmud.SleepAfterTheTheatres
