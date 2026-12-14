import VerifiedTalmud.Catalog
/-! 67a:5–7. The first flag selects the first version, the second that the change is only a matter of salt or spice. In the first version it counts only when the dish lacks nothing and is still not eaten because of it. The flags are as above. In the second version even a dish that merely lacks salt or spice now counts as spoiled, and the mixture is permitted. -/
namespace Talmud.FlavorThatSpoilsThePot
open Catalog

def paragraph5 : List String := ["אמר", "ריש", "לקיש", "נותן", "טעם", "לפגם", "שאמרו", "לא", "שיאמרו", "קדירה", "זו", "חסירה", "מלח", "יתירה", "מלח", "חסירה", "תבלין", "יתירה", "תבלין", "אלא", "כל", "שאין", "חסירה", "כלום", "ואינה", "נאכלת", "מפני", "זה"]
def paragraph6 : List String := ["ואיכא", "דאמרי", "אמר", "ריש", "לקיש", "נותן", "טעם", "לפגם", "שאמרו", "אין", "אומרין", "קדירה", "זו", "חסירה", "מלח", "יתירה", "מלח", "חסירה", "תבלין", "יתירה", "תבלין", "אלא", "השתא", "מיהא", "הא", "פגמה"]
def paragraph7 : List String := ["אמר", "ר'", "אבהו", "אמר", "רבי", "יוחנן", "כל", "שטעמו", "וממשו", "אסור", "לוקין", "עליו", "וזהו", "כזית", "בכדי", "אכילת", "פרס"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev permitted (firstVersion seasoningOnly : Bool) := !firstVersion || !seasoningOnly
abbrev lashes (taste substance : Bool) := taste && substance

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 28).take 4 = ["ואיכא", "דאמרי", "אמר", "ריש"]) else
  if p = «rabbi-abahu» then decide ((words.drop 56).take 3 = ["אבהו", "אמר", "רבי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 59).take 3 = ["יוחנן", "כל", "שטעמו"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 19).take 9 = ["אלא", "כל", "שאין", "חסירה", "כלום", "ואינה", "נאכלת", "מפני", "זה"]) ∧
    (permitted true true = false ∧ permitted true false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 49).take 5 = ["אלא", "השתא", "מיהא", "הא", "פגמה"]) ∧
    (permitted false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FlavorThatSpoilsThePot
