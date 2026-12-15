import VerifiedTalmud.Catalog
/-! 6a:5–6. Represent town identity by equality. Kitron’s allotment transfers along that equality. The objection compares Zebulun’s complaint with Naphtali’s position. Distinguish the names without inferring a new allocation. -/
namespace Talmud.KitronAndTheTribalAllotmentObjection
open Catalog

def paragraph5 : List String := ["אמר", "זעירא", "קטרון", "זו", "ציפורי", "ולמה", "נקרא", "שמה", "ציפורי", "שיושבת", "בראש", "ההר", "כצפור"]
def paragraph6 : List String := ["וקטרון", "ציפורי", "היא", "והא", "קטרון", "בחלקו", "של", "זבולון", "הואי", "דכתיב", "(שופטים", "א,", "ל)", "זבולון", "לא", "הוריש", "את", "יושבי", "קטרון", "ואת", "יושבי", "נהלול", "וזבולון", "מתרעם", "על", "מדותיו", "הוה", "שנאמר", "(שופטים", "ה,", "יח)", "זבולון", "עם", "חרף", "נפשו", "למות", "מה", "טעם", "משום", "דנפתלי", "על", "מרומי", "שדה"]

def words : List String := paragraph5 ++ paragraph6
abbrev assigned60 (territory : Nat → Nat) (town tribe : Nat) := territory town = tribe
abbrev tribes60 := («zevulun»,«naftali»)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 1 = ["זעירא"]) else
  if p = «zevulun» then decide ((words.drop 20).take 1 = ["זבולון"]) else
  if p = «naftali» then decide ((words.drop 52).take 1 = ["דנפתלי"]) else
  false

theorem textualCase (f : Nat → Nat) (k t z : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «zevulun» = true ∧
     inPassage «naftali» = true ∧
     (words.drop 2).take 3 = ["קטרון", "זו", "ציפורי"] ∧
     (words.drop 16).take 6 = ["והא", "קטרון", "בחלקו", "של", "זבולון", "הואי"]) ∧
    (k = t → assigned60 f k z → assigned60 f t z) := by
  refine ⟨by decide, ?_⟩
  intro h hk
  exact h ▸ hk

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «zevulun» = true ∧
     inPassage «naftali» = true ∧
     (words.drop 44).take 5 = ["זבולון", "עם", "חרף", "נפשו", "למות"] ∧
     (words.drop 51).take 5 = ["משום", "דנפתלי", "על", "מרומי", "שדה"]) ∧
    (tribes60.1 ≠ tribes60.2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KitronAndTheTribalAllotmentObjection
