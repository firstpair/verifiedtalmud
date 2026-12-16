import VerifiedTalmud.Catalog
/-! 4:5:1. Number the festival days starting with one. The first permission concerns dismantling the booth, the second removing the vessels. -/
namespace Talmud.TheEighthDayAndTheVessels
open Catalog

def words : List String := ["משנה:", "הַהַלֵּל", "וְהַשִּׂמְחָה", "שְׁמוֹנָה", "כֵּיצַד.", "מְלַמֵּד", "שֶׁאָדָם", "חַיָיב", "בִּכְבוֹד", "יוֹם", "טוֹב", "הָאַחֲרוֹן", "שֶׁל", "חָג", "כִּשְׁאָר", "כָּל", "יְמוֹת", "הֶחָג.", "סוּכָּה", "שִׁבְעָה", "כֵּיצַד", "גָּמַר", "מִלּוֹכַל", "לֹא", "יַתִּיר", "אֶת", "סוּכָּתוֹ", "אֲבָל", "מוֹרִיד", "הוּא", "אֶת", "הַכֵּלִים", "מִן", "הַמִּנְחָה", "וּלְמַעְלָן", "בִּשְׁבִיל", "כְבוֹד", "יוֹם", "טוֹב", "הָאַחֲרוֹן:"]

abbrev praise1217 (day : Nat) := 1 ≤ day ∧ day ≤ 8
abbrev booth1217 (day : Nat) := 1 ≤ day ∧ day ≤ 7
abbrev afterMeal1217 (fromMinhah : Bool) := (false,fromMinhah)

theorem textualCase (d : Nat) :
    ((words.drop 1).take 4 = ["הַהַלֵּל", "וְהַשִּׂמְחָה", "שְׁמוֹנָה", "כֵּיצַד."] ∧
     (words.drop 18).take 3 = ["סוּכָּה", "שִׁבְעָה", "כֵּיצַד"]) ∧
    ((praise1217 d ∧ ¬ booth1217 d) ↔ d = 8) := by
  refine ⟨by decide, ?_⟩
  unfold praise1217 booth1217
  omega

theorem consequence (m : Bool) :
    ((words.drop 21).take 19 = ["גָּמַר", "מִלּוֹכַל", "לֹא", "יַתִּיר", "אֶת", "סוּכָּתוֹ", "אֲבָל", "מוֹרִיד", "הוּא", "אֶת", "הַכֵּלִים", "מִן", "הַמִּנְחָה", "וּלְמַעְלָן", "בִּשְׁבִיל", "כְבוֹד", "יוֹם", "טוֹב", "הָאַחֲרוֹן:"]) ∧
    ((afterMeal1217 m).1 = false ∧ ((afterMeal1217 m).2 = true ↔ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TheEighthDayAndTheVessels
