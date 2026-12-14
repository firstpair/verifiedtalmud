import VerifiedTalmud.Catalog
/-! 2:7:2. A true flag marks Rabbi Elazar, who reads it as accepted by all. An unblemished firstborn is sold only alive. A blemished one may also be sold slaughtered. -/
namespace Talmud.BetrothalWithPortionScope
open Catalog

def words : List String := ["הלכה:", "הַמְקַדֵּשׁ", "בְּחֶלְקוֹ", "כול׳.", "רִבִּי", "לָעְזָר", "אָמַר.", "דִּבְרֵי", "הַכֹּל.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "בְּמַחֲלוֹקֶת.", "תַּמָּן", "תַּנִּינָן.", "הַבְּכוֹר", "מוֹכְרִין", "אוֹתוֹ", "תָּמִים", "חַי", "וּבַעַל", "מוּם", "וְשָׁחוּט.", "וּמְקַדְּשִׁין", "בּוֹ", "אֶת", "הָאִשָּׁה."]

abbrev unanimous (elazar : Bool) := elazar
abbrev saleable (unblemished alive : Bool) := !unblemished || alive

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 5).take 1 = ["לָעְזָר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 1 = ["יוֹחָנָן"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 9 = ["רִבִּי", "לָעְזָר", "אָמַר.", "דִּבְרֵי", "הַכֹּל.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "בְּמַחֲלוֹקֶת."]) ∧
    (unanimous a ≠ unanimous b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (u a : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 8 = ["הַבְּכוֹר", "מוֹכְרִין", "אוֹתוֹ", "תָּמִים", "חַי", "וּבַעַל", "מוּם", "וְשָׁחוּט."]) ∧
    (saleable u a = false ↔ u = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases a <;> decide

end Talmud.BetrothalWithPortionScope
