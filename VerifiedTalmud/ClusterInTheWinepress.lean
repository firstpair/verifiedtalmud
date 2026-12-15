import VerifiedTalmud.Catalog
/-! 75b:4–5. The first flag marks wine in or around the touched cluster, the second that clusters interrupt the flow. In the winepress the clusters interrupt, so wine away from the cluster stays pure. The flags are as before. The cluster and all its surroundings are impure. Rabbi Yirmeya is named in either version, as the one taught or as the father of the one taught. -/
namespace Talmud.ClusterInTheWinepress
open Catalog

def paragraph4 : List String := ["התם", "לא", "מפסק", "ולא", "מידי", "הכא", "מפסקי", "אשכולות"]
def paragraph5 : List String := ["אורו", "ליה", "רבנן", "לר'", "ירמיה", "ואמרי", "לה", "לבריה", "דרבי", "ירמיה", "כדברי", "האומר", "אשכול", "וכל", "סביבותיו", "טמאין", "וכל", "הגת", "כולה", "טהורה:"]

def words : List String := paragraph4 ++ paragraph5
abbrev impure (inCluster interrupted : Bool) : Bool := inCluster || !interrupted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 16).take 2 = ["דרבי", "ירמיה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 5).take 3 = ["הכא", "מפסקי", "אשכולות"]) ∧
    (impure c true = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 20).take 4 = ["אשכול", "וכל", "סביבותיו", "טמאין"]) ∧
    (impure true i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ClusterInTheWinepress
