import VerifiedTalmud.Catalog
/-! 122a:2–3. Under the proposed distinction only an animal separation preserves the difference between Akiva and Yishmael. Both assignments now yield nullification of the attached flesh. -/
namespace Talmud.FleshLeftOnTheHide
open Catalog

def paragraph2 : List String := ["אי", "אליבא", "דר'", "ישמעאל", "האמר", "לא", "מבטל", "עור", "ואי", "אליבא", "דר\"ע", "פשיטא", "האמר", "מבטל", "עור"]
def paragraph3 : List String := ["לעולם", "אליבא", "דרבי", "ישמעאל", "וכי", "אמר", "רבי", "ישמעאל", "לא", "מבטל", "עור", "ה\"מ", "שפלטתו", "חיה", "אבל", "פלטתו", "סכין", "בטיל"]

def words : List String := paragraph2 ++ paragraph3
abbrev nullified (akiva knife : Bool) := akiva || knife

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 21).take 2 = ["רבי", "ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 10).take 1 = ["דר\"ע"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 12).take 3 = ["האמר", "מבטל", "עור"] ∧
     (words.drop 26).take 3 = ["ה\"מ", "שפלטתו", "חיה"]) ∧
    ((nullified true k ≠ nullified false k) ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 29).take 4 = ["אבל", "פלטתו", "סכין", "בטיל"]) ∧
    (nullified a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FleshLeftOnTheHide
