import VerifiedTalmud.Catalog
/-! 43a:10–11. The first flag marks a minor, the second a woman. The plural “and they shall take” makes even a minor, who was unfit to collect the ashes, fit here; Rabbi Yehuda is the Tanna Rabbi Yehuda bar Ilai. The flags are as before. The verse says “and he shall put”, not “and she shall put”. -/
namespace Talmud.PluralTakersAndTheMinorWhoSanctifies
open Catalog

def paragraph10 : List String := ["ורבי", "יהודה", "אם", "כן", "לימא", "קרא", "ולקח", "מאי", "ולקחו", "דאפי'", "קטן", "דפסלי", "לך", "התם", "הכא", "כשר"]
def paragraph11 : List String := ["אשה", "מנא", "ליה", "ונתן", "ולא", "ונתנה", "ורבנן", "אי", "כתב", "רחמנא", "ולקח", "ונתן", "ה\"א", "עד", "דשקיל", "חד", "ויהיב", "חד", "כתב", "רחמנא", "ולקחו"]

def words : List String := paragraph10 ++ paragraph11
abbrev fitToSanctify (woman : Bool) : Bool := !woman
abbrev fitToCollect (minor woman : Bool) : Bool := !minor && !woman

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["ורבי", "יהודה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 2 = ["מאי", "ולקחו"]) ∧
    (fitToCollect true false = false ∧ fitToSanctify false = true ∧ fitToCollect m false = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 3 = ["ונתן", "ולא", "ונתנה"]) ∧
    (fitToSanctify true = false ∧ fitToCollect m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.PluralTakersAndTheMinorWhoSanctifies
