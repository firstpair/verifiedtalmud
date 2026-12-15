import VerifiedTalmud.Catalog
/-! 9:1:9. The first flag marks a husband who waived his rights to her property, the second that she died. The question is who inherits her under the Sages; the husband who waived does not. The first flag marks the waiver, the second that she has brothers. Her brothers inherit her. -/
namespace Talmud.BrothersInheritUnderTheSages
open Catalog

def words : List String := ["בְּעוֹן", "קוֹמֵי", "רִבִּי", "יוֹחָנָן.", "דִּבְרֵי", "חֲכָמִים.", "מֵתָה", "מִי", "יוֹרְשָׁהּ.", "אִלֵּין.", "אֲחֶיהָ", "יוֹרְשִׁין", "אוֹתָהּ."]

abbrev husbandInherits (waived _died : Bool) : Bool := !waived
abbrev brothersInherit (waived hasBrothers : Bool) : Bool := waived && hasBrothers

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 3 = ["קוֹמֵי", "רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["בְּעוֹן", "קוֹמֵי", "רִבִּי", "יוֹחָנָן."]) ∧
    (husbandInherits true d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 2 = ["אֲחֶיהָ", "יוֹרְשִׁין"]) ∧
    (brothersInherit true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BrothersInheritUnderTheSages
