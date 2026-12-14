import VerifiedTalmud.Catalog
/-! 24b:2–4. The flags record that the verse says finger about that rite and that the change was made in that rite. The flags record that the verse states finger and that it states priesthood. -/
namespace Talmud.FingerMeansRightHand
open Catalog

def paragraph2 : List String := ["אמר", "אביי", "הא", "דרבי", "אלעזר", "ברבי", "שמעון", "מפקא", "מדאבוה", "ומפקא", "מדרבנן", "דתניא", "רבי", "אלעזר", "ברבי", "שמעון", "אומר", "כל", "מקום", "שנאמר", "אצבע", "בקבלה", "שינה", "בקבלה", "פסול", "בנתינה", "כשר", "וכל", "מקום", "שנאמר", "אצבע", "בנתינה", "שינה", "בנתינה", "פסול", "בקבלה", "כשר"]
def paragraph3 : List String := ["והיכן", "נאמר", "אצבע", "בנתינה", "דכתיב", "(שמות", "כט,", "יב)", "ולקחת", "מדם", "הפר", "ונתת", "על", "קרנות", "המזבח", "באצבעך", "וקסבר", "מקרא", "נדרש", "לפניו", "ולא", "לפני", "פניו", "ולאחריו:"]
def paragraph4 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "כל", "מקום", "שנאמר", "אצבע", "וכהונה", "אינה", "אלא", "ימין"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev invalid (fingerStatedThere changedThere : Bool) := fingerStatedThere && changedThere
abbrev rightOnly (finger priesthood : Bool) := finger && priesthood

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 4).take 3 = ["אלעזר", "ברבי", "שמעון"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 62).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 68).take 1 = ["יוחנן"]) else
  false

theorem textualCase (f c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 22).take 5 = ["שינה", "בקבלה", "פסול", "בנתינה", "כשר"]) ∧
    (invalid f c = true ↔ f = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases c <;> decide

theorem consequence (f p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 69).take 8 = ["כל", "מקום", "שנאמר", "אצבע", "וכהונה", "אינה", "אלא", "ימין"]) ∧
    (rightOnly f p = true ↔ f = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases p <;> decide

end Talmud.FingerMeansRightHand
