import VerifiedTalmud.Catalog
/-! 4:7:4. Attach the three places to their respective subjects. Distinguish Hiyya bar Abba from Hiyya the Elder. -/
namespace Talmud.StonesAtAcco
open Catalog

def words : List String := ["רִבִּי", "חִיָיה", "בַּר", "אַבָּא", "מִתְעַגֵּל", "בַּהֲדָה", "אֵילְיסִיס", "דְּטִיבֵּרִיָּא.", "רִבִּי", "חִיָיה", "רוֹבָה", "מַתְקַל", "כִּיפֵי."]

inductive Place where | acco | jordan | tiberias deriving DecidableEq
def acts := [(«rabbi-yose-b-chanina»,Place.acco),(«rav-zera»,Place.jordan),(«rabbi-chiyya-b-abba»,Place.tiberias)]
theorem three : (acts.map Prod.fst).Nodup ∧ (acts.map Prod.snd).Nodup ∧
    («rabbi-yose-b-chanina»,.acco) ∈ acts ∧ («rav-zera»,.jordan) ∈ acts ∧ («rabbi-chiyya-b-abba»,.tiberias) ∈ acts := by decide
theorem identity : («rabbi-chiyya-b-abba»,Place.tiberias) ∈ acts ∧ («rabbi-chiyya»,Place.tiberias) ∉ acts ∧
    (words.drop 1).take 1 = (words.drop 9).take 1 ∧ words[2]? ≠ words[10]? := by decide
theorem order : (acts.map Prod.fst).drop 1 = [«rav-zera»,«rabbi-chiyya-b-abba»] ∧ «rabbi-chiyya» ≠ «rabbi-chiyya-b-abba» := by decide

end Talmud.StonesAtAcco
