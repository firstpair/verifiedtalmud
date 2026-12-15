import VerifiedTalmud.Catalog
/-! 5a:9–11. First flag: houses and courtyards open into it; second: it is longer than it is wide. Without both it is not permitted by a side post or cross beam. Same flags. An alley opened in its middle wall would be wider than long, so it fails Rav Naḥman’s definition; hence it must be at least four cubits long. -/
namespace Talmud.AlleyLongerThanItIsWide
open Catalog

def paragraph9 : List String := ["אמר", "אביי", "מנא", "אמינא", "לה", "דתניא", "אין", "מבוי", "ניתר", "בלחי", "וקורה", "עד", "שיהו", "בתים", "וחצרות", "פתוחין", "לתוכו"]
def paragraph10 : List String := ["ואי", "בד'", "היכי", "משכחת", "ליה"]
def paragraph11 : List String := ["וכי", "תימא", "דפתח", "לה", "בדופן", "האמצעי", "והאמר", "רב", "נחמן", "נקיטינן", "איזהו", "מבוי", "שניתר", "בלחי", "וקורה", "כל", "שארכו", "יתר", "על", "רחבו", "ובתים", "וחצרות", "פתוחין", "לתוכו"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev alleyPermitted (housesOpen longerThanWide : Bool) : Bool := housesOpen && longerThanWide
abbrev minCubits : Nat := 4

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 29).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 6).take 11 = ["אין", "מבוי", "ניתר", "בלחי", "וקורה", "עד", "שיהו", "בתים", "וחצרות", "פתוחין", "לתוכו"]) ∧
    (alleyPermitted true true = true ∧ alleyPermitted false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (h : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 37).take 9 = ["כל", "שארכו", "יתר", "על", "רחבו", "ובתים", "וחצרות", "פתוחין", "לתוכו"]) ∧
    (alleyPermitted true false = false ∧ minCubits = 4 ∧ alleyPermitted h true = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.AlleyLongerThanItIsWide
