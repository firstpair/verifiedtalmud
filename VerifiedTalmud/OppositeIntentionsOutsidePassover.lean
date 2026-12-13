import VerifiedTalmud.Catalog
/-! 5:2:9. Restrict the partial rulings to this reversal. The opposite answers require the off-season date, slaughter under its own designation and intended application under another. Only Reish Lakish is assigned an invalidating answer for this reversal. No decision is inferred for a different intention. -/
namespace Talmud.OppositeIntentionsOutsidePassover
open Catalog

def words : List String := ["מַה", "נְפִיק", "מִן", "בֵּינֵיהוֹן.", "אָמַר", "רִבִּי", "שְׁמוּאֵל", "בַּר", "אֶבְדַּוּמָא.", "חִילּוּפִּין.", "בִּשָׁאָר", "יְמוֹת", "הַשָּׁנָה.", "שְׁחָטוֹ", "לִשְׁמוֹ", "לִזְרוֹק", "דָּמוֹ", "שֶׁלֹּא", "לִשְׁמוֹ", "בִּשָׁאָר", "יְמוֹת", "הַשָּׁנָה.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן", "כָּשֵׁר.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "פָּסוּל."]

def outcome (p : Person) (outside own other : Bool) := if outside && own && other then if p = «rabbi-yochanan-b-napacha» then some true else if p = «rabbi-shimon-b-lakish» then some false else none else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 24).take 2 = ["דְּרִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 29).take 4 = ["דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  false

theorem textualCase (a b c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 13).take 9 = ["שְׁחָטוֹ", "לִשְׁמוֹ", "לִזְרוֹק", "דָּמוֹ", "שֶׁלֹּא", "לִשְׁמוֹ", "בִּשָׁאָר", "יְמוֹת", "הַשָּׁנָה."] ∧
     (words.drop 26).take 1 = ["כָּשֵׁר."] ∧
     (words.drop 33).take 1 = ["פָּסוּל."]) ∧
    ((outcome «rabbi-yochanan-b-napacha» a b c = some true ∧ outcome «rabbi-shimon-b-lakish» a b c = some false) ↔ a = true ∧ b = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence (p : Person) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 27).take 7 = ["עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "פָּסוּל."]) ∧
    (outcome p true true true = some false ↔ p = «rabbi-shimon-b-lakish») := by
  refine ⟨by decide, ?_⟩
  by_cases h : p = «rabbi-yochanan-b-napacha»
  · subst p
    decide
  · simp [outcome,h]

end Talmud.OppositeIntentionsOutsidePassover
