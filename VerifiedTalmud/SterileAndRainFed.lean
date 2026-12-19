import VerifiedTalmud.Catalog
import VerifiedTalmud.SterileOnionsAndThirtyDays
/-! 2:6:2. For these onions the gloss spells out sterility as failure to produce seed. It does not define a period of irrigation. Take these rural onions as the specified class. Use Rebbi Mana’s withholding test for rain-fed treatment before the new year independently of their botanical sterility. -/
namespace Talmud.SterileAndRainFed
open Catalog

def words : List String := ["הלכה:", "מַהוּ", "בְּצָלִין", "הַסָּרִיסִין", "אִילֵּין", "בּוֹצְלַיָיא", "כּוּפְרַיָא", "דְּלָא", "עָבְדִין", "זֶרַע."]

def context2s6p1 : List String := ["משנה:", "בְּצָלִים", "הַסָּרִיסִים", "וּפוּל", "הַמִּצְרִי", "שֶׁמָּנַע", "מֵהֶן", "מַיִם", "שְׁלֹשִׁים", "יוֹם", "לִפְנֵי", "רֹאשׁ", "הַשָּׁנָה", "מִתְעַשְּׂרִין", "לְשֶׁעָבַר", "וּמוּתָּרִין", "בַּשְּׁבִיעִית", "וְאִם", "לָאו", "אֲסוּרִין", "בַּשְּׁבִיעִית", "וּמִתְעַשְּׂרִין", "לְשָׁנָה", "הַבָּאָה.", "וְשֶׁל", "בַּעַל", "שֶׁמָּנַע", "מֵהֶן", "מַיִם", "שְׁתֵּי", "עוֹנוֹת", "דִּבְרֵי", "רִבִּי", "מֵאִיר", "וַחֲכָמִים", "אוֹמְרִים", "שָׁלֹשׁ."]
def context2s6p3 : List String := ["אָמַר", "רִבִּי", "מָנָא", "מִכֵּיוָן", "שֶׁמָּנַע", "מֵהֶן", "מַיִם", "שְׁלֹשִׁים", "יוֹם", "לִפְנֵי", "רֹאשׁ", "הַשָּׁנָה", "נַעֲשׂוּ", "כְבַעַל."]
def sterile (setsSeed : Bool) := !setsSeed
def qualifies (setsSeed : Bool) (days : Nat) := sterile setsSeed && SterileOnionsAndThirtyDays.seedLike days
def inPassage (p : Person) : Bool :=
  if p = «rabbi-mana-(ii)» then decide ((context2s6p3.drop 0).take 3 = ["אָמַר", "רִבִּי", "מָנָא"]) else
  false

theorem textualCase (produces : Bool) :
    ((words.drop 1).take 3 = ["מַהוּ", "בְּצָלִין", "הַסָּרִיסִין"] ∧
     (words.drop 7).take 3 = ["דְּלָא", "עָבְדִין", "זֶרַע."]) ∧
    (((context2s6p1.drop 1).take 2 = ["בְּצָלִים", "הַסָּרִיסִים"]) ∧ (sterile produces = true ↔ produces = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases produces <;> decide

theorem consequence (days : Nat) :
    (inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 4).take 3 = ["אִילֵּין", "בּוֹצְלַיָיא", "כּוּפְרַיָא"]) ∧
    (qualifies false days = true ↔ 30 ≤ days) := by
  refine ⟨by decide, ?_⟩
  simp [qualifies, sterile, SterileOnionsAndThirtyDays.seedLike]

end Talmud.SterileAndRainFed
