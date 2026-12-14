import VerifiedTalmud.Catalog
/-! 114a:6–9. The first flag marks Beit Shammai’s premise that the day causes the wine, the second the rule that the frequent blessing comes first. Beit Hillel holds that wine causes the kiddush, and adds that the wine blessing is frequent; either reason puts the wine first. The first flag marks a statement made after the Divine Voice, the second Rabbi Yehoshua’s view that a Divine Voice is disregarded. Before the Voice it needed stating; after it, only on Rabbi Yehoshua’s view. -/
namespace Talmud.WineBeforeTheDayAtKiddush
open Catalog

def paragraph6 : List String := ["וב\"ה", "אומרים", "מברך", "על", "היין", "ואח\"כ", "מברך", "על", "היום", "מפני", "שהיין", "גורם", "לקידוש", "שתאמר", "דבר", "אחר", "ברכת", "היין", "תדירה", "וברכת", "היום", "אינה", "תדירה", "תדיר", "ושאינו", "תדיר", "תדיר", "קודם", "והילכתא", "כדברי", "ב\"ה"]
def paragraph7 : List String := ["מאי", "ד\"א", "וכ\"ת", "התם", "תרתי", "והכא", "חדא", "הכא", "נמי", "תרתי", "נינהו", "תדיר", "ושאינו", "תדיר", "תדיר", "קודם"]
def paragraph8 : List String := ["והלכה", "כדברי", "ב\"ה", "פשיטא", "דהא", "נפיק", "בת", "קול", "איבעית", "אימא", "קודם", "בת", "קול"]
def paragraph9 : List String := ["ואי", "בעית", "אימא", "לאחר", "בת", "קול", "ורבי", "יהושע", "היא", "דאמר", "אין", "משגיחין", "בבת", "קול:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev wineFirst (dayCausesWine frequentFirst : Bool) := !dayCausesWine || frequentFirst
abbrev stated (afterBatKol yehoshuaView : Bool) := !afterBatKol || yehoshuaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 66).take 3 = ["ורבי", "יהושע", "היא"]) else
  false

theorem textualCase (d f : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 9).take 4 = ["מפני", "שהיין", "גורם", "לקידוש"]) ∧
    (wineFirst false f = true ∧ wineFirst d true = true ∧ wineFirst true false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases f <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 66).take 8 = ["ורבי", "יהושע", "היא", "דאמר", "אין", "משגיחין", "בבת", "קול:"]) ∧
    (stated false y = true ∧ stated true true = true ∧ stated true false = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.WineBeforeTheDayAtKiddush
