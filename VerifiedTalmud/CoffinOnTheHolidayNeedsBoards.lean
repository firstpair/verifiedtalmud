import VerifiedTalmud.Catalog
/-! 1:6:1. The flags mark Rebbi Jehudah’s view and that boards are already at hand. The first tanna allows a temporary grave and a coffin without condition. Rebbi Jehudah (the Tanna Rabbi Yehuda bar Il’ai) forbids making a coffin unless boards are ready; with boards it is allowed even on his view. -/
namespace Talmud.CoffinOnTheHolidayNeedsBoards
open Catalog

def words : List String := ["משנה:", "אֵין", "חוֹפְרִין", "כּוּכִין", "וּקְבָרוֹת", "בַּמּוֹעֵד.", "אֲבָל", "מְחַנְּכִים", "אֶת", "הַכּוּכִין", "וְעוֹשִׂין", "נִבְרֶכֶת", "וְאָרוֹן", "עִם", "הַמֵּת", "בֶּחָצֵר.", "רִבִּי", "יְהוּדָה", "אוֹסֵר", "אֶלָּא", "אִם", "כֵּן", "יֵשׁ", "עִמּוֹ", "נְסָרִים:"]

abbrev mayMakeCoffin (rJudahsView hasBoards : Bool) : Bool := !rJudahsView || hasBoards

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 16).take 3 = ["רִבִּי", "יְהוּדָה", "אוֹסֵר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 3 = ["וְעוֹשִׂין", "נִבְרֶכֶת", "וְאָרוֹן"]) ∧
    (mayMakeCoffin false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 9 = ["רִבִּי", "יְהוּדָה", "אוֹסֵר", "אֶלָּא", "אִם", "כֵּן", "יֵשׁ", "עִמּוֹ", "נְסָרִים:"]) ∧
    (mayMakeCoffin true false = false ∧ mayMakeCoffin true true = true ∧ mayMakeCoffin r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.CoffinOnTheHolidayNeedsBoards
