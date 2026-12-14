import VerifiedTalmud.Catalog
/-! 2:1:13. The pair records raising and then eating. The question is which of the two views Rabbi Yehuda follows. Eating follows Rabbi Eliezer and burning follows Rabbi Yehoshua. The alternatives agree exactly when the same view is followed. -/
namespace Talmud.RaiseAndEatOrBurn
open Catalog

def words : List String := ["הֵיךְ", "סָבַר", "רִבִּי", "יוּדָה", "כְּרִבִּי", "לִיעֶזֶר", "אוֹ", "כְּרִבִּי", "יְהוֹשֻׁעַ.", "כְּרִבִּי", "לִיעֶזֶר", "מַעֲלֶה", "וְאוֹכֵל.", "כְּרִבִּי", "יְהוֹשֻׁעַ", "מַעֲלֶה", "וְשׂוֹרֵף."]

abbrev outcome (likeEliezer : Bool) : Bool × Bool := (true, likeEliezer)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 1 = ["יוּדָה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 5).take 1 = ["לִיעֶזֶר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 8).take 1 = ["יְהוֹשֻׁעַ."]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 9 = ["הֵיךְ", "סָבַר", "רִבִּי", "יוּדָה", "כְּרִבִּי", "לִיעֶזֶר", "אוֹ", "כְּרִבִּי", "יְהוֹשֻׁעַ."]) ∧
    ((outcome a).1 = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 9).take 4 = ["כְּרִבִּי", "לִיעֶזֶר", "מַעֲלֶה", "וְאוֹכֵל."] ∧
     (words.drop 13).take 4 = ["כְּרִבִּי", "יְהוֹשֻׁעַ", "מַעֲלֶה", "וְשׂוֹרֵף."]) ∧
    (outcome a = outcome b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RaiseAndEatOrBurn
