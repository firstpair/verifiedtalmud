import VerifiedTalmud.Catalog
/-! 17a:10–12. Burning the handful intending to burn the frankincense tomorrow, and the frankincense intending to eat the remainder tomorrow, makes the offering piggul. The flags are the three possible grounds. Rav Hamnuna and Rav Adda bar Ahava each have two catalog entries and are left unnamed. Rabbi Ḥanina holds neither that burning renders burning piggul nor that half a permitter suffices; the intent here spreads over the whole offering. Without that, nothing would make it piggul. -/
namespace Talmud.ThoughtSpreadsOverTheWholeOffering
open Catalog

def paragraph10 : List String := ["אמר", "רב", "המנונא", "הא", "מילתא", "אבלע", "לי", "רבי", "חנינא", "ותקילא", "לי", "ככוליה", "תלמודאי", "הקטיר", "קומץ", "להקטיר", "לבונה", "(ולבונה)", "לאכול", "שירים", "למחר", "פגול"]
def paragraph11 : List String := ["מאי", "קמ\"ל", "אי", "הקטרה", "מפגלת", "הקטרה", "קמ\"ל", "לימא", "הקטיר", "קומץ", "להקטיר", "לבונה", "אי", "מפגלין", "בחצי", "מתיר", "קמ\"ל", "לימא", "הקטיר", "קומץ", "לאכול", "שירים", "למחר", "אי", "תרוייהו", "(אתא)", "קמ\"ל", "לימא", "הקטיר", "קומץ", "להקטיר", "לבונה", "ולאכול", "שירים", "למחר"]
def paragraph12 : List String := ["אמר", "רב", "אדא", "בר", "אהבה", "לעולם", "קסבר", "אין", "הקטרה", "מפגלת", "הקטרה", "ואין", "מפגלין", "בחצי", "מתיר", "ושאני", "הכא", "דפשטא", "ליה", "מחשבה", "בכולה", "מנחה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev piggul (burnRendersBurn halfPermitter spreads : Bool) : Bool := burnRendersBurn || halfPermitter || spreads

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 5).take 4 = ["אבלע", "לי", "רבי", "חנינא"]) else
  false

theorem textualCase (b h : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 15).take 7 = ["להקטיר", "לבונה", "(ולבונה)", "לאכול", "שירים", "למחר", "פגול"]) ∧
    (piggul b h true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases h <;> decide

theorem consequence  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 62).take 10 = ["לעולם", "קסבר", "אין", "הקטרה", "מפגלת", "הקטרה", "ואין", "מפגלין", "בחצי", "מתיר"]) ∧
    (piggul false false true = true ∧ piggul false false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThoughtSpreadsOverTheWholeOffering
