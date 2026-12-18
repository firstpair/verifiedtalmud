import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.GranddaughterObjection
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 8:2:11.
MODELING: Two opposing answers occur without individual assignment to Hanania and Mana. Test the challenge from the comparative case, taking extension of its eligibility as a further premise. -/

def argument (qualifies : Prop) (comparison : Prop) (transfers : Prop) := comparison ∧ transfers → qualifies

def adverse (qualifies : Prop) := ¬qualifies

def attribution11 : List String := ["כֹּהֵן", "שֶׁבָּא", "עַל", "גְּרוּשָׁה", "וְהוֹלִיד", "בַּת", "וּבַת", "בַּת", "מַהוּ.", "רִבִּי", "חֲנָניָה", "וְרִבִּי", "מָנָא.", "חַד", "אָמַר.", "כְּשֵׁירָה.", "וְחַד", "אָמַר.", "פְּסוּלָה.", "מָתִיב", "מָאן", "דְּאָמַר", "כְּשֵׁירָה", "לְמָאן", "דְּאָמַר", "פְּסוּלָה.", "בַּת", "חָלָל", "זָכָר", "אֵינָהּ", "חֲלָלָה", "מִכְּהוּנָּה.", "אֵינָהּ", "מִיִּשְׂרָאֵל.", "מָה", "אַתְּ", "פּוֹסְלָהּ."]

def participant (p : Person) : Bool :=
  if p = «hanania-granddaughter» then decide ((attribution11.drop 9).take 2 = ["רִבִּי", "חֲנָניָה"]) else
  if p = «mana-granddaughter» then decide ((attribution11.drop 11).take 2 = ["וְרִבִּי", "מָנָא."]) else
  false

theorem costOfAdverseAnswer (qualifies : Prop) (comparison : Prop) (transfers : Prop) : (participant «hanania-granddaughter» = true ∧
     participant «mana-granddaughter» = true) ∧
    (adverse qualifies → (argument qualifies comparison transfers ↔ ¬comparison ∨ ¬transfers)) := by
  refine ⟨by decide, ?_⟩
  unfold argument adverse at *
  grind

-- The only report is that the answers differ. Either allocation is possible.
def disagrees (vote : Person → Bool) : Prop :=
  vote «hanania-granddaughter» ≠ vote «mana-granddaughter»

theorem whenEvidenceDecides (comparison : Prop) (transfers : Prop) : (participant «hanania-granddaughter» = true ∧
     participant «mana-granddaughter» = true) ∧
    (∀ b : Bool, ∃ vote : Person → Bool, disagrees vote ∧
      vote «hanania-granddaughter» = b ∧ vote «mana-granddaughter» = !b) ∧
    (comparison → (argument True comparison transfers ∧ argument False comparison transfers ↔ ¬transfers)) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro b
    refine ⟨fun p => if p = «hanania-granddaughter» then b else !b, ?_⟩
    unfold disagrees
    cases b <;> decide
  unfold argument at *
  grind

end Talmud.GranddaughterObjection
