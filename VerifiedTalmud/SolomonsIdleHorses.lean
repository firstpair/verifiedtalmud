import VerifiedTalmud.Catalog
/-! 2:6:5. The flags mark that the owner is the king and that the horses were in use. Solomon’s horses were idle. The flags mark a private person and that he keeps many wives, horses or silver. A private person is permitted all of them. -/
namespace Talmud.SolomonsIdleHorses
open Catalog

def words : List String := ["לֹא", "יַרְבֶּה", "לּוֹ", "סוּסִים.", "וְכָתוּב", "וַיְהִי", "לִשְׁלֹמֹה", "אַרְבָּעִים", "אֶלֶף", "אוּרְיוֹת", "סוּסִים", "לְמֶרְכָּבוֹ", "וּשְׁנֵים", "עָשָׂר", "אֶלֶף", "פָּרָשִׁים.", "בַּטְלָנִים", "הָיוּ.", "וְהַהֶדְיוֹט", "מוּתָּר", "בְּכוּלָּן."]

abbrev forbiddenHorses (king inUse : Bool) : Bool := king && inUse
abbrev privatePermitted (privatePerson many : Bool) : Bool := privatePerson

def inPassage (p : Person) : Bool :=
  if p = «king-solomon» then decide ((words.drop 5).take 3 = ["וַיְהִי", "לִשְׁלֹמֹה", "אַרְבָּעִים"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «king-solomon» = true ∧
     (words.drop 15).take 2 = ["פָּרָשִׁים.", "בַּטְלָנִים"]) ∧
    (forbiddenHorses true false = false ∧ forbiddenHorses true true = true ∧ forbiddenHorses false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (m : Bool) :
    (inPassage «king-solomon» = true ∧
     (words.drop 18).take 2 = ["וְהַהֶדְיוֹט", "מוּתָּר"]) ∧
    (privatePermitted true m = true ∧ privatePermitted false true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.SolomonsIdleHorses
