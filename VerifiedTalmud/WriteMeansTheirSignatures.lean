import VerifiedTalmud.Catalog
/-! 66b:12–14. The first flag says the agents had a scribe write it, the second that the husband said “tell others”. Shmuel in Rabbi’s name rules with Rabbi Yose (ben Ḥalafta) that verbal directives cannot be handed to an agent. If “write” refers to their signatures, the writing of the bill becomes like saying “tell others”, which Rabbi Yose concedes. Rabbi Yirmeyah and Rav Ḥisda then test whether he concedes it. -/
namespace Talmud.WriteMeansTheirSignatures
open Catalog

def paragraph12 : List String := ["ואי", "סבירא", "לן", "דהאי", "כתובו", "כתב", "ידן", "הוא", "הא", "כתב", "הגט", "כשר", "והאמר", "שמואל", "אמר", "רבי", "הלכה", "כר'", "יוסי", "דאמר", "מילי", "לא", "מימסרן", "לשליח"]
def paragraph13 : List String := ["אמרי", "אי", "סבירי", "לן", "דכתובו", "כתב", "ידן", "הוא", "כתב", "הגט", "נעשה", "כאומר", "אמרו", "ומודה", "ר'", "יוסי", "באומר", "אמרו", "ומי", "מודה", "ר'", "יוסי", "באומר", "אמרו", "והתנן", "כתב", "סופר", "ועד", "כשר", "ואמר", "ר'", "ירמיה", "חתם", "סופר", "שנינו"]
def paragraph14 : List String := ["ואמר", "רב", "חסדא", "מתני'", "מני", "ר'", "יוסי", "היא", "דאמר", "מילי", "לא", "מימסרן", "לשליח"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev valid (scribeWrote saidTellOthers : Bool) : Bool := !scribeWrote || saidTellOthers

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 12).take 2 = ["והאמר", "שמואל"]) else
  if p = «rabi» then decide ((words.drop 14).take 3 = ["אמר", "רבי", "הלכה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 17).take 3 = ["כר'", "יוסי", "דאמר"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 53).take 3 = ["ואמר", "ר'", "ירמיה"]) else
  if p = «rav-chisda» then decide ((words.drop 59).take 3 = ["ואמר", "רב", "חסדא"]) else
  false

theorem textualCase (s t : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 16).take 8 = ["הלכה", "כר'", "יוסי", "דאמר", "מילי", "לא", "מימסרן", "לשליח"]) ∧
    (valid s t = false ↔ s = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

theorem consequence (s t : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 32).take 5 = ["כתב", "הגט", "נעשה", "כאומר", "אמרו"]) ∧
    (valid s true = true ∧ valid false t = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

end Talmud.WriteMeansTheirSignatures
