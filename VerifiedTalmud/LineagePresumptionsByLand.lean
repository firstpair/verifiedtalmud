import VerifiedTalmud.Catalog
/-! 71a:14–15. The first flag marks Babylonia as against the other lands. The Land of Israel, which follows each family’s own presumption, is outside this model. One clause implies that an unknown family is fit and the other that it is unfit. The difficulty is answered by Rav Huna bar Taḥlifa in the name of Rav. -/
namespace Talmud.LineagePresumptionsByLand
open Catalog

def paragraph14 : List String := ["אמר", "שמואל", "משמיה", "דסבא", "בבל", "בחזקת", "כשרה", "עומדת", "עד", "שיודע", "לך", "במה", "נפסלה", "שאר", "ארצות", "בחזקת", "פסול", "הן", "עומדות", "עד", "שיודע", "לך", "במה", "נכשרה", "ארץ", "ישראל", "מוחזק", "לפסול", "פסול", "מוחזק", "לכשר", "כשר"]
def paragraph15 : List String := ["הא", "גופא", "קשיא", "אמרת", "מוחזק", "לפסול", "פסול", "הא", "סתמא", "כשר", "והדר", "תני", "מוחזק", "לכשר", "כשר", "הא", "סתמא", "פסול", "אמר", "רב", "הונא", "בר", "תחליפא", "משמיה", "דרב", "לא", "קשיא"]

def words : List String := paragraph14 ++ paragraph15
abbrev presumedFit (babylonia known knownFit : Bool) := if known then knownFit else babylonia

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["אמר", "שמואל"]) else
  if p = «rav» then decide ((words.drop 55).take 2 = ["משמיה", "דרב"]) else
  false

theorem textualCase (b k : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 4).take 9 = ["בבל", "בחזקת", "כשרה", "עומדת", "עד", "שיודע", "לך", "במה", "נפסלה"] ∧
     (words.drop 13).take 6 = ["שאר", "ארצות", "בחזקת", "פסול", "הן", "עומדות"]) ∧
    (presumedFit b false k = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases k <;> decide

theorem consequence (d : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 36).take 6 = ["מוחזק", "לפסול", "פסול", "הא", "סתמא", "כשר"] ∧
     (words.drop 44).take 6 = ["מוחזק", "לכשר", "כשר", "הא", "סתמא", "פסול"]) ∧
    ((d = true ∧ d = false) ↔ False) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.LineagePresumptionsByLand
