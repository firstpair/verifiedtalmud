import VerifiedTalmud.Catalog
/-! 2:6:3–4. Days are counted before the New Year. Once water has been withheld from them for thirty days, they become like rain-fed plants. The flags mark a retroactive change and produce picked both within and after the thirty days. If they became seed retroactively, produce picked within and after the thirty days may be tithed one for the other; if only from then on, it may not. -/
namespace Talmud.SterileOnionsAndThirtyDays
open Catalog

def paragraph3 : List String := ["אָמַר", "רִבִּי", "מָנָא", "מִכֵּיוָן", "שֶׁמָּנַע", "מֵהֶן", "מַיִם", "שְׁלֹשִׁים", "יוֹם", "לִפְנֵי", "רֹאשׁ", "הַשָּׁנָה", "נַעֲשׂוּ", "כְבַעַל."]
def paragraph4 : List String := ["רִבִּי", "יוֹנָה", "בָּעֵי", "לְמַפְרֵיעוֹ", "הוּא", "נַעֲשֶׂה", "זֶרַע", "זַרְעוֹ", "מִיכָּן", "וְלָבֹא.", "מַה", "נְפַק", "מִבֵּינֵיהוֹן", "לָקַט", "בְּתוֹךְ", "שְׁלֹשִׁים", "וּלְאַחַר", "שְׁלֹשִׁים.", "אִין", "תֵּימַר", "לְמַפְרֵיעוֹ", "הוּא", "נַעֲשֶׂה", "זֶרַע", "מְעַשֵּׂר", "מִזֶּה", "עַל", "זֶה", "אִין", "תֵּימַר", "מִיכָּן", "וְלָבֹא", "אֵינוֹ", "מְעַשֵּׂר", "מִזֶּה", "עַל", "זֶה."]

def words : List String := paragraph3 ++ paragraph4
abbrev seedLike (daysWithheld : Nat) : Bool := decide (30 ≤ daysWithheld)
abbrev tithesOneForOther (retroactive mixedPicking : Bool) := retroactive || !mixedPicking

def inPassage (p : Person) : Bool :=
  if p = «rabbi-mana-(ii)» then decide ((words.drop 0).take 3 = ["אָמַר", "רִבִּי", "מָנָא"]) else
  if p = «rabbi-yonah» then decide ((words.drop 14).take 3 = ["רִבִּי", "יוֹנָה", "בָּעֵי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-mana-(ii)» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 7).take 5 = ["שְׁלֹשִׁים", "יוֹם", "לִפְנֵי", "רֹאשׁ", "הַשָּׁנָה"]) ∧
    (seedLike 30 = true ∧ seedLike 29 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-mana-(ii)» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 32).take 6 = ["אִין", "תֵּימַר", "לְמַפְרֵיעוֹ", "הוּא", "נַעֲשֶׂה", "זֶרַע"]) ∧
    (tithesOneForOther true m = true ∧ tithesOneForOther false true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.SterileOnionsAndThirtyDays
