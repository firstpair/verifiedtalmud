import VerifiedTalmud.Catalog
/-! 9:3:3. Code the navel as 1, the nose as 2 and the neck as 3. Rabbi Eliezer ben Yaakov, who holds the view, is left unnamed because two sages bear the name. The verse cited by Rabbi Simon in the name of Rabbi Yehoshua ben Levi mentions only the neck. -/
namespace Talmud.MeasuredFromTheNeck
open Catalog

def words : List String := ["רִבִּי", "אֱלִיעזֶר", "בֶּן", "יַעֲקֹב", "אוֹמֵר", "מִמְּקוֹם", "שֶׁנַעֲשֶׂה", "חָלָל", "מִצַּוָָּארוֹ.", "מַה", "טַעֲמָא.", "רִבִּי", "סִימוֹן", "בְשֶׁם", "רִבִּי", "יְהוֹשֻׁעַ", "[בֶּן", "לֵוִי].", "לָתֵת", "אוֹתָהּ", "עַל", "צַוְארֵי", "חַלְלֵי", "רְשָׁעִים."]

abbrev agrees (woundPlace measurePlace : Nat) : Bool := woundPlace == measurePlace

def inPassage (p : Person) : Bool :=
  if p = «rabbi-simon» then decide ((words.drop 11).take 2 = ["רִבִּי", "סִימוֹן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 14).take 2 = ["רִבִּי", "יְהוֹשֻׁעַ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 5).take 4 = ["מִמְּקוֹם", "שֶׁנַעֲשֶׂה", "חָלָל", "מִצַּוָָּארוֹ."]) ∧
    (agrees 3 3 = true ∧ agrees 3 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 18).take 6 = ["לָתֵת", "אוֹתָהּ", "עַל", "צַוְארֵי", "חַלְלֵי", "רְשָׁעִים."]) ∧
    (n = 1 → n + 0 = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MeasuredFromTheNeck
