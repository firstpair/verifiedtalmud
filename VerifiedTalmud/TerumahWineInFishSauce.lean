import VerifiedTalmud.Catalog
/-! 11:1:4. In the report from Rabbi Yoḥanan, the view permitting the addition of terumah wine to fish sauce is precisely the view forbidding a non-priest to eat the finished mixture. Switching authorities while moving from permission to mix to permission for a non-priest gives the same answer. Keeping the same authority reverses it. -/
namespace Talmud.TerumahWineInFishSauce
open Catalog

def words : List String := ["רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "דְּרִבִּי", "הִיא", "דְּתַנֵּי", "יַיִן", "לְמוּרִיֵּיס", "רִבִּי", "מַתִּיר", "וְרִבִּי", "אֶלְעָזָר", "בֵּי", "רִבִּי", "שִׁמְעוֹן", "אוֹסֵר.", "לְפִיכָךְ", "אִם", "עָבַר", "וּנְתָנוֹ", "רִבִּי", "אוֹסֵר", "לְזָרִים.", "וְרִבִּי", "אֶלְעָזָר", "בֵּי", "רִבִּי", "שִׁמְעוֹן", "מַתִּיר", "לְזָרִים."]

def mayMix (rabbi : Bool) := rabbi
def nonPriestAfter (rabbi : Bool) := !rabbi

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 1 = ["רִבִּי"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 12).take 5 = ["וְרִבִּי", "אֶלְעָזָר", "בֵּי", "רִבִּי", "שִׁמְעוֹן"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 10 = ["יַיִן", "לְמוּרִיֵּיס", "רִבִּי", "מַתִּיר", "וְרִבִּי", "אֶלְעָזָר", "בֵּי", "רִבִּי", "שִׁמְעוֹן", "אוֹסֵר."] ∧
     (words.drop 22).take 10 = ["רִבִּי", "אוֹסֵר", "לְזָרִים.", "וְרִבִּי", "אֶלְעָזָר", "בֵּי", "רִבִּי", "שִׁמְעוֹן", "מַתִּיר", "לְזָרִים."]) ∧
    (mayMix r = true ↔ nonPriestAfter r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 7 = ["לְפִיכָךְ", "אִם", "עָבַר", "וּנְתָנוֹ", "רִבִּי", "אוֹסֵר", "לְזָרִים."] ∧
     (words.drop 25).take 7 = ["וְרִבִּי", "אֶלְעָזָר", "בֵּי", "רִבִּי", "שִׁמְעוֹן", "מַתִּיר", "לְזָרִים."]) ∧
    (mayMix r = nonPriestAfter (!r) ∧ mayMix r ≠ nonPriestAfter r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TerumahWineInFishSauce
