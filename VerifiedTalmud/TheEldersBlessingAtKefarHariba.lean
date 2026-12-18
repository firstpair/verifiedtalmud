import VerifiedTalmud.Catalog
/-! 4:5:15. Both readings retain the initial refusal of aid. Classify the second verb separately, using the English edition for the sense of the emendation. The two second verbs are textual alternatives. Count only the meaning contributed by that position. -/
namespace Talmud.TheEldersBlessingAtKefarHariba
open Catalog

def words : List String := ["[שְׁנֵי", "אַחִים", "הֲווֹן", "בִּכְפַר", "חֲרִיבָה.", "וַהֲווֹן", "רוֹמִים", "אָזְלִין", "עֲלֵיהוֹן", "וּמְקַטְּלִין", "לוֹן.", "וְאָמְרִין.", "כָּלַ", "סַמָּא", "דְמִילְּתָא", "נֵיתֵי", "כְלִילָא", "עַל", "רִישֵׁיהוֹן.", "אָמְרִין.", "מַבְדִּקִינָן", "אוֹף", "חַד", "זְמַן.", "מִנָפְקִין", "פְּגַע", "בֵּיהּ", "חַד", "סַב.", "אֲמַר", "לוֹן.", "בָּריֵיכוֹן", "סְעוֹדִינְכוֹן.", "אָמַר.", "לֹא", "יִסְעוֹד", "וְלֹא", "[יִסְמוֹךְ]", "<יִכְסוֹף>", "הֲלֹא", "אַתָּה", "אֱלֹקים", "זְנַחְתָּנוּ.]"]

inductive Reading1828 where | support | obstruct deriving DecidableEq
abbrev rejectsSupport1828 : Reading1828 → Bool | .support => true | .obstruct => false
abbrev rejectsObstruction1828 : Reading1828 → Bool | .support => false | .obstruct => true

theorem textualCase (r : Reading1828) :
    ((words.drop 31).take 2 = ["בָּריֵיכוֹן", "סְעוֹדִינְכוֹן."] ∧
     (words.drop 34).take 5 = ["לֹא", "יִסְעוֹד", "וְלֹא", "[יִסְמוֹךְ]", "<יִכְסוֹף>"]) ∧
    (rejectsObstruction1828 r = true ↔ r = .obstruct) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Reading1828) :
    ((words.drop 34).take 5 = ["לֹא", "יִסְעוֹד", "וְלֹא", "[יִסְמוֹךְ]", "<יִכְסוֹף>"]) ∧
    (rejectsSupport1828 r = true ↔ rejectsObstruction1828 r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheEldersBlessingAtKefarHariba
