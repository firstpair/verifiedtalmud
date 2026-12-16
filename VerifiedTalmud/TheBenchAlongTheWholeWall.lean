import VerifiedTalmud.Catalog
/-! 7:2:5. Keep the bench along the whole wall and distinguish the two named widths by unit. Record one eruv first and two second. At each stated width the two permissions are complementary. Intermediate widths are not classified. -/
namespace Talmud.TheBenchAlongTheWholeWall
open Catalog

def words : List String := ["עָשָׂה", "מִסְטָוָוה", "עַל", "פְּנֵי", "כָל", "הַכּוֹתֶל", "וְְיֵשׁ", "בּוֹ", "רוֹחַב", "אַרְבָּעָה", "טְפָחִים.", "מְעָרְבִין", "שְׁנַיִם", "וְאֵין", "מְעָרְבִין", "אֶחָד.", "אַרְבַּע", "אַמּוֹת", "מְעָרְבִין", "אֶחָד", "וְאֵין", "מְעָרְבִין", "שְׁנַיִם."]

inductive Width1049 where
  | fourHands | fourCubits
  deriving DecidableEq
open Width1049
def options1049 : Width1049 → Bool × Bool
  | fourHands => (false,true)
  | fourCubits => (true,false)

theorem textualCase (w : Width1049) :
    ((words.drop 8).take 8 = ["רוֹחַב", "אַרְבָּעָה", "טְפָחִים.", "מְעָרְבִין", "שְׁנַיִם", "וְאֵין", "מְעָרְבִין", "אֶחָד."] ∧
     (words.drop 16).take 7 = ["אַרְבַּע", "אַמּוֹת", "מְעָרְבִין", "אֶחָד", "וְאֵין", "מְעָרְבִין", "שְׁנַיִם."]) ∧
    ((options1049 w).1 = true ↔ w = fourCubits) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Width1049) :
    ((words.drop 11).take 5 = ["מְעָרְבִין", "שְׁנַיִם", "וְאֵין", "מְעָרְבִין", "אֶחָד."] ∧
     (words.drop 18).take 5 = ["מְעָרְבִין", "אֶחָד", "וְאֵין", "מְעָרְבִין", "שְׁנַיִם."]) ∧
    ((options1049 w).1 ≠ (options1049 w).2) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TheBenchAlongTheWholeWall
