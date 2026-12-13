import VerifiedTalmud.Catalog
/-! 3:5:3. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.PebblesInTheValley
open Catalog

def words : List String := ["רִבִּי", "יַעֲקֹב", "בַּר", "בּוּן", "בְּשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "זֹאת", "אוֹמֶרֶת", "שֶׁאָסוּר", "לְלַקֵּט", "צְרוֹרוֹת", "מִתּוֹךְ", "שְׂדֵה", "חֲבֵירוֹ", "דִּי", "מְנַכֵּשׁ", "וִיהַב", "עִיסְבֵּיהּ", "עֲלֵיהוֹן.", "הָדָא", "דְתֵימָר", "בְבִקְעָה", "אֲבָל", "בֶּהָרִים", "וּבִטְרָשִׁים", "מוּתָּר", "וְטִיבוּ", "חָשַׁב", "לֵיהּ."]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-shimon-b-lakish» then atWords ["שִׁמְעוֹן", "בֶּן", "לָקִישׁ."] else
  []

theorem field :
    witness «rabbi-shimon-b-lakish» = [6] ∧
    atWords ["שֶׁאָסוּר", "לְלַקֵּט", "צְרוֹרוֹת"] = [11] ∧
    atWords ["מִתּוֹךְ", "שְׂדֵה", "חֲבֵירוֹ"] = [14] := by decide

theorem terrain :
    witness «rabbi-shimon-b-lakish» = [6] ∧
    atWords ["הָדָא", "דְתֵימָר", "בְבִקְעָה"] = [22] ∧
    atWords ["אֲבָל", "בֶּהָרִים", "וּבִטְרָשִׁים", "מוּתָּר"] = [25] := by decide

end Talmud.PebblesInTheValley
