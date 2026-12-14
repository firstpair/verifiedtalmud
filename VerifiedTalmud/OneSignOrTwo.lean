import VerifiedTalmud.Catalog
/-! 65b:9–10. One organ, the gullet or the windpipe, for the sin offering; two for the burnt offering. The first flag selects his view; false selects the mishna’s. The second records that the verse forbids separating. The chain runs through Rabbi Shimon ben Elyakim, Rabbi Elazar ben Pedat and Rabbi Elazar ben Shammua. -/
namespace Talmud.OneSignOrTwo
open Catalog

def paragraph9 : List String := ["מכלל", "דבעינן", "דרוב", "בשר", "בתחילה", "אין", "והתניא", "כיצד", "מולקין", "חטאת", "העוף", "חותך", "שדרה", "ומפרקת", "בלא", "רוב", "בשר", "עד", "שמגיע", "לוושט", "או", "לקנה", "הגיע", "לוושט", "או", "לקנה", "חותך", "סימן", "אחד", "או", "רובו", "ורוב", "בשר", "עמו", "ובעולה", "שנים", "או", "רוב", "שנים"]
def paragraph10 : List String := ["אמרוה", "קמיה", "דרבי", "ירמיה", "אמר", "לא", "שמיע", "להו", "הא", "דא\"ר", "שמעון", "בן", "אליקים", "משום", "רבי", "אלעזר", "בן", "פדת", "משום", "ר\"א", "בן", "שמוע", "אומר", "היה", "ר\"א", "בר'", "שמעון", "שמעתי", "בחטאת", "העוף", "שמבדילין", "ומאי", "לא", "יבדיל"]

def words : List String := paragraph9 ++ paragraph10
abbrev separates (elazarView verseForbids : Bool) := elazarView || !verseForbids

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 41).take 2 = ["דרבי", "ירמיה"]) else
  if p = «rabbi-shimon-b-eliyakim» then decide ((words.drop 49).take 3 = ["שמעון", "בן", "אליקים"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 53).take 4 = ["רבי", "אלעזר", "בן", "פדת"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 59).take 3 = ["בן", "שמוע", "אומר"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 65).take 2 = ["שמעון", "שמעתי"]) else
  false

theorem textualCase (sinOffering burntOffering : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-shimon-b-eliyakim» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 34).take 5 = ["ובעולה", "שנים", "או", "רוב", "שנים"]) ∧
    (sinOffering = 1 → burntOffering = 2 → sinOffering < burntOffering) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (v : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-shimon-b-eliyakim» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 66).take 4 = ["שמעתי", "בחטאת", "העוף", "שמבדילין"]) ∧
    (separates true v = true ∧ (separates false v = true ↔ v = false)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.OneSignOrTwo
