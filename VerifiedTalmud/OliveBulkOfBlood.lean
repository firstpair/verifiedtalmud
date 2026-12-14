import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 87b:9–10. The second flag is whether there is an olive-bulk. A true flag marks its blood. -/
namespace Talmud.OliveBulkOfBlood
open Catalog

def paragraph9 : List String := ["ר'", "אסי", "מנהרביל", "אומר", "בצללתא", "דדמא", "רבי", "ירמיה", "מדפתי", "אמר", "ענוש", "כרת", "והוא", "דאיכא", "כזית", "במתניתא", "תנא", "מטמאים", "באהל", "והוא", "דאיכא", "רביעית"]
def paragraph10 : List String := ["תנן", "התם", "כל", "משקה", "המת", "טהורין", "חוץ", "מדמו", "וכל", "מראה", "אדמומית", "שבו", "מטמאין", "באהל", "ומשקה", "המת", "טהורין", "ורמינהו", "משקה", "טבול", "יום", "(משקין", "היוצאין", "ממנו)", "כמשקין", "שנוגע", "בהן"]

def words : List String := paragraph9 ++ paragraph10
abbrev karet (thisBlood oliveBulk : Bool) := thisBlood && oliveBulk
abbrev pureLiquid (blood : Bool) := !blood

def inPassage (p : Person) : Bool :=
  if p = «rav-yirmeyah-of-difti» then decide ((words.drop 7).take 2 = ["ירמיה", "מדפתי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-yirmeyah-of-difti» = true ∧
     (words.drop 10).take 5 = ["ענוש", "כרת", "והוא", "דאיכא", "כזית"]) ∧
    (karet true o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-yirmeyah-of-difti» = true ∧
     (words.drop 24).take 6 = ["כל", "משקה", "המת", "טהורין", "חוץ", "מדמו"]) ∧
    (pureLiquid b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.OliveBulkOfBlood
