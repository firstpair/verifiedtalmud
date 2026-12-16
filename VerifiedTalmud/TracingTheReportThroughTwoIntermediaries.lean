import VerifiedTalmud.Catalog
/-! 6:1:4. Compare one report with and without a known informant. The former is testimony relayed from another witness. In the described chain X heard from Y and Y from Z. The discussion calls this report unfounded. Restrict the classification to these examples. -/
namespace Talmud.TracingTheReportThroughTwoIntermediaries
open Catalog

def words : List String := ["מַה", "נָן", "קַיָימִין.", "אִין", "בְּהַהוּא", "דְשָׁמַע", "וְלָא", "יָדַע", "מִן", "מָאן", "שָׁמַע.", "כְּעוֹף", "הַפּוֹרֵחַ", "הוּא.", "וְאִין", "בְּהַהוּא", "דְשָׁמַע", "וְיָדַע", "מִמָּאן", "שָׁמַע.", "כְּעֵד", "מִפִּי", "עֵד", "הוּא.", "אֶלָּא", "כֵן", "אֲנָן", "קַיָימִין", "פְּלוֹנִי", "מִפְּלוֹנִי", "וּפְלוֹנִי", "מִפְּלוֹנִי.", "מִילָּה", "דְלֵית", "בָּהּ", "תֶּימֶלִיוֹסִים."]

abbrev report434 (known : Bool) (links : Nat) := if !known then "anonymous" else if links = 1 then "single relay" else "chain"

theorem textualCase  :
    ((words.drop 6).take 8 = ["וְלָא", "יָדַע", "מִן", "מָאן", "שָׁמַע.", "כְּעוֹף", "הַפּוֹרֵחַ", "הוּא."] ∧
     (words.drop 17).take 7 = ["וְיָדַע", "מִמָּאן", "שָׁמַע.", "כְּעֵד", "מִפִּי", "עֵד", "הוּא."]) ∧
    (report434 false 1 = "anonymous" ∧ report434 true 1 = "single relay") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 8 = ["פְּלוֹנִי", "מִפְּלוֹנִי", "וּפְלוֹנִי", "מִפְּלוֹנִי.", "מִילָּה", "דְלֵית", "בָּהּ", "תֶּימֶלִיוֹסִים."]) ∧
    (report434 true 2 = "chain" ∧ report434 true 2 ≠ report434 true 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TracingTheReportThroughTwoIntermediaries
