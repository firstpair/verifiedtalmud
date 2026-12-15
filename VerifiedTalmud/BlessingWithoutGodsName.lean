import VerifiedTalmud.Catalog
/-! 12a:16–17. There one says “Who forms the radiant lights”, a long blessing whose conclusion is itself a blessing. The first flag is a long blessing; the second that it has an independent conclusion. Rav requires the mention of God’s name; Rabbi Yoḥanan also requires mention of His kingship. The flags are the name of God, kingship, and whether Rabbi Yoḥanan’s view applies. -/
namespace Talmud.BlessingWithoutGodsName
open Catalog

def paragraph16 : List String := ["שאני", "התם", "דקאמר", "ברוך", "יוצר", "המאורות"]
def paragraph17 : List String := ["הניחא", "לרב", "דאמר", "כל", "ברכה", "שאין", "בה", "הזכרת", "השם", "אינה", "ברכה", "שפיר", "אלא", "לר'", "יוחנן", "דאמר", "כל", "ברכה", "שאין", "בה", "מלכות", "אינה", "ברכה", "מאי", "איכא", "למימר"]

def words : List String := paragraph16 ++ paragraph17
abbrev validBlessing (nameOfGod kingship rYochanan : Bool) : Bool := nameOfGod && (!rYochanan || kingship)
abbrev proofRejected (longBlessing : Bool) (conclusion : Bool) : Bool := longBlessing && conclusion

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 7).take 1 = ["לרב"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 2 = ["לר'", "יוחנן"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 6 = ["שאני", "התם", "דקאמר", "ברוך", "יוצר", "המאורות"]) ∧
    (proofRejected true true = true ∧ proofRejected l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (k r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 22).take 7 = ["כל", "ברכה", "שאין", "בה", "מלכות", "אינה", "ברכה"]) ∧
    (validBlessing true k false = true ∧ validBlessing true false true = false ∧ validBlessing false k r = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases r <;> decide

end Talmud.BlessingWithoutGodsName
