import VerifiedTalmud.Catalog
/-! 72b:2–4. The first flag marks an animal of a kosher kind, the second one that was once fit. Rabbi Meir limits the slaughter to the animal’s own body, so it does not purify the limb of the fetus; the theorem records the rule for the body. The flags are as before. A non-kosher animal never had a period of fitness, so its slaughter does not purify. -/
namespace Talmud.SlaughterPurifiesTheTereifa
open Catalog

def paragraph2 : List String := ["אמר", "להם", "ר\"מ", "לא", "אם", "טיהרה", "שחיטת", "טרפה", "אותה", "דבר", "שגופה", "תטהר", "את", "האבר", "דבר", "שאינו", "גופה"]
def paragraph3 : List String := ["מנין", "לטרפה", "ששחיטתה", "מטהרתה", "בהמה", "טמאה", "אסורה", "באכילה", "אף", "טרפה", "אסורה", "באכילה", "מה", "בהמה", "טמאה", "אין", "שחיטתה", "מטהרתה", "אף", "טרפה", "לא", "תטהרנה", "שחיטה"]
def paragraph4 : List String := ["לא", "אם", "אמרת", "בבהמה", "טמאה", "שלא", "היתה", "לה", "שעת", "הכושר", "תאמר", "בטרפה", "שהיתה", "לה", "שעת", "הכושר"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev slaughterPurifies (kosherKind hadFitness : Bool) : Bool := kosherKind && hadFitness

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 8 = ["לא", "אם", "טיהרה", "שחיטת", "טרפה", "אותה", "דבר", "שגופה"]) ∧
    (slaughterPurifies k true = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 45).take 5 = ["שלא", "היתה", "לה", "שעת", "הכושר"]) ∧
    (slaughterPurifies false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.SlaughterPurifiesTheTereifa
