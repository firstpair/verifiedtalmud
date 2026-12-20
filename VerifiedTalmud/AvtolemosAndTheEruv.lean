import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 35a:13. Keep the pair endorsing the eruv and the two named people in the report as separate lists. The five unnamed elders do not supply a patronymic for Avtolemos. The opening and the report share the two words for the doubtful eruv. The following word differs by its introductory letter and punctuation. Preserve the five words of the transmission formula for independent comparisons. -/
namespace Talmud.AvtolemosAndTheEruv
open Catalog

def words : List String := ["ר'", "יוסי", "ור\"ש", "אומרים", "ספק", "עירוב", "כשר", "אמר", "ר'", "יוסי", "אבטולמוס", "העיד", "משום", "חמשה", "זקנים", "על", "ספק", "עירוב", "שכשר:"]


def firstNouns := (words.drop 4).take 2
def lastNouns := (words.drop 16).take 2
def chain := (words.drop 10).take 5
def attributed (speakers : List Person) (p : Person) := speakers.contains p
def opening : List Person := [«rabbi-yose-b-chalafta»,«shimon-bar-yochai»]
def report : List Person := [«rabbi-yose-b-chalafta»,«avtolemos-five-elders»]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 1 = ["יוסי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 1 = ["ור\"ש"]) else
  if p = «avtolemos-five-elders» then decide ((words.drop 10).take 1 = ["אבטולמוס"]) else
  false

theorem commonName (p : Person) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «avtolemos-five-elders» = true ∧
     (words.drop 1).take 6 = ["יוסי", "ור\"ש", "אומרים", "ספק", "עירוב", "כשר"] ∧
     (words.drop 9).take 6 = ["יוסי", "אבטולמוס", "העיד", "משום", "חמשה", "זקנים"]) ∧
    ((attributed opening p = true ∧ attributed report p = true) ↔ p = «rabbi-yose-b-chalafta») := by
  refine ⟨by decide, ?_⟩
  have ne : «shimon-bar-yochai» ≠ «avtolemos-five-elders» := by decide
  simp [attributed,opening,report]
  grind

theorem lineAndReprise :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «avtolemos-five-elders» = true ∧
     (words.drop 4).take 3 = ["ספק", "עירוב", "כשר"] ∧
     (words.drop 10).take 9 = ["אבטולמוס", "העיד", "משום", "חמשה", "זקנים", "על", "ספק", "עירוב", "שכשר:"]) ∧
    (firstNouns = lastNouns ∧ words[6]? ≠ words[18]? ∧ chain.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AvtolemosAndTheEruv
