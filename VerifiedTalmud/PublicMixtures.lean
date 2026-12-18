import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PublicMixtures
open Catalog

/- SOURCE: Horayot 11a:16–18.
MODELING: Use Yohanan’s reconstruction in paragraph 17 naming Yose son of Yehuda, unlike the opening Yehuda. Follow English allocation of the anonymous pair in 18. Limit to discussed violations. -/

def expanded (p : Person) (torah : Prop) (mixed : Prop) (publicBan : Prop) := p=«rabbi-yose-b-yehudah» ∧ (torah ∨ mixed ∧ publicBan)

def attribution16 : List String := ["תנו", "רבנן", "אכל", "חלב", "זהו", "מומר", "ואיזהו", "מומר", "אכל", "נבילות", "וטריפות", "שקצים", "ורמשים", "ושתה", "יין", "נסך", "רבי", "יהודה", "אומר", "אף", "הלובש", "כלאים", "אמר", "מר", "אכל", "חלב", "זהו", "מומר", "ואיזהו", "מומר", "אוכל", "נבילות", "כו'", "מאי", "קאמר"]
def attribution17 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "ה\"ק", "אכל", "חלב", "לתאבון", "הרי", "זה", "מומר", "להכעיס", "הרי", "זה", "צדוקי", "ואיזהו", "מומר", "דבסתמו", "צדוקי", "הוי", "אומר", "אוכל", "נבילה", "וטריפה", "שקצים", "ורמשים", "ושתה", "יין", "נסך", "רבי", "יוסי", "ברבי", "יהודה", "אומר", "אף", "הלובש", "כלאים"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution16.drop 16).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((attribution17.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution17.drop 6).take 1 = ["יוחנן"]) else
  false

theorem onlyRabbinicExtension (torah : Prop) (mixed : Prop) (publicBan : Prop) : (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbah-bar-bar-chanah» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (expanded «rabbi-yose-b-yehudah» torah mixed publicBan ∧ ¬torah ↔ ¬torah ∧ mixed ∧ publicBan) := by
  refine ⟨by decide, ?_⟩
  unfold expanded at *
  grind

theorem publicityMatters (torah : Prop) (mixed : Prop) : (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbah-bar-bar-chanah» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (expanded «rabbi-yose-b-yehudah» torah mixed True ∧ ¬expanded «rabbi-yose-b-yehudah» torah mixed False ↔ mixed ∧ ¬torah) := by
  refine ⟨by decide, ?_⟩
  unfold expanded at *
  grind

end Talmud.PublicMixtures
