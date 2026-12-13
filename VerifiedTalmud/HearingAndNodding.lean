import VerifiedTalmud.Catalog
/-! 1:1:8. Rabbi Ezra’s question distinguishes hearing a voice once from seeing three nods. The thresholds differ for one or two signals. Requiring three spoken signals as well would always imply the stated spoken threshold, but the converse fails at one. -/
namespace Talmud.HearingAndNodding
open Catalog

def words : List String := ["רִבִּי", "עֶזְרָא", "בְּעָא", "קוֹמֵי", "רִבִּי", "מָנָא", "כְּמַה", "דְּתֵימַר", "עַד", "שֶׁיָּרְכִין", "בְּרֹאשׁוֹ", "שְׁלֹשָׁה", "פְעָמִים", "וְדִכְוָותָהּ", "עַד", "שֶׁיִּשְׁמְעוּ", "קוֹלוֹ", "שְׁלֹשָׁה", "פְעָמִים.", "אָמַר", "לֵיהּ", "לִשְׁמִיעַת", "הַקּוֹל", "פַּעַם", "אַחַת.", "לְהַרְכָנַת", "הָרֹאשׁ", "שְׁלֹשָׁה", "פְעָמִים."]

def enough (voice : Bool) (n : Nat) := (if voice then 1 else 3) ≤ n

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ezra» then decide ((words.drop 0).take 2 = ["רִבִּי", "עֶזְרָא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-ezra» = true ∧
     (words.drop 21).take 8 = ["לִשְׁמִיעַת", "הַקּוֹל", "פַּעַם", "אַחַת.", "לְהַרְכָנַת", "הָרֹאשׁ", "שְׁלֹשָׁה", "פְעָמִים."]) ∧
    ((enough true n ∧ ¬enough false n) ↔ n = 1 ∨ n = 2) := by
  refine ⟨by decide, ?_⟩
  simp [enough]
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-ezra» = true ∧
     (words.drop 8).take 5 = ["עַד", "שֶׁיָּרְכִין", "בְּרֹאשׁוֹ", "שְׁלֹשָׁה", "פְעָמִים"]) ∧
    ((enough false n → enough true n) ∧ enough true 1 ∧ ¬enough false 1) := by
  refine ⟨by decide, ?_⟩
  simp [enough]
  omega

end Talmud.HearingAndNodding
