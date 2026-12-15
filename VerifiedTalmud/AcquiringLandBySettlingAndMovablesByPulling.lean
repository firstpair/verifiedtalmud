import VerifiedTalmud.Catalog
/-! 26a:10–11. The flags mark that the buyer settled in it and that the property is land: “your cities that you have taken” were taken by dwelling. Plain Ḥizkiya is Ḥizkiya son of Rabbi Ḥiyya; the school of Rabbi Yishmael gives a further verse. The flags mark that the item is movable and that it passes from hand to hand, as “or buy from the hand of your neighbour” implies. -/
namespace Talmud.AcquiringLandBySettlingAndMovablesByPulling
open Catalog

def paragraph10 : List String := ["ובחזקה:", "מנלן", "אמר", "חזקיה", "אמר", "קרא", "(ירמיהו", "מ,", "י)", "ושבו", "בעריכם", "אשר", "תפשתם", "במה", "תפשתם", "בישיבה", "דבי", "ר'", "ישמעאל", "תנא", "(דברים", "יא,", "לא)", "וירשתם", "אותה", "וישבתם", "בה", "במה", "ירשתם", "בישיבה:"]
def paragraph11 : List String := ["ושאין", "להם", "אחריות", "אין", "נקנין", "אלא", "במשיכה:", "מנלן", "דכתיב", "(ויקרא", "כה,", "יד)", "וכי", "תמכרו", "ממכר", "לעמיתך", "או", "קנה", "מיד", "עמיתך", "דבר", "הנקנה", "מיד", "ליד"]

def words : List String := paragraph10 ++ paragraph11
abbrev acquiredBySettling (settled isLand : Bool) : Bool := settled && isLand
abbrev acquiredByPulling (movable handToHand : Bool) : Bool := movable && handToHand

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 3).take 1 = ["חזקיה"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 18).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (s l : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 13).take 3 = ["במה", "תפשתם", "בישיבה"]) ∧
    (acquiredBySettling s l = true ↔ s = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

theorem consequence (m h : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 50).take 4 = ["דבר", "הנקנה", "מיד", "ליד"]) ∧
    (acquiredByPulling m h = true ↔ m = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases h <;> decide

end Talmud.AcquiringLandBySettlingAndMovablesByPulling
