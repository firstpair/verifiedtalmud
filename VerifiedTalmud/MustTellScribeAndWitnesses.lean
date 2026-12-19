import VerifiedTalmud.Catalog
/-! 7:2:1. The flag says whether he instructed both; void. He tells scribe and witnesses. -/
namespace Talmud.MustTellScribeAndWitnesses
open Catalog

def words : List String := ["משנה:", "אָמְרוּ", "לוֹ", "נִכְתּוֹב", "גֵּט", "לְאִשְׁתָּךְ.", "אָמַר", "לָהֶם", "כְּתֹבוּ", "אָמְרוּ", "לַסּוֹפֵר", "וְכָתַב", "לָעֵדִים", "וְחָתְמוּ.", "אַף", "עַל", "פִּי", "שֶׁכְּתָבוּהוּ", "וַחֲתָמוּהוּ", "וּנְתָנוּהוּ", "לוֹ", "וְחָזַר", "וּנְתָנוֹ", "לָהּ", "הֲרֵי", "זֶה", "גֵּט", "בָּטֵל", "עַד", "שֶׁיֹּאמַר", "לַסּוֹפֵר", "כְּתוֹב", "וְלָעֵדִים", "חֲתוֹמוּ."]

abbrev valid4252 (instructed : Bool) : Bool := instructed

theorem textualCase  :
    ((words.drop 24).take 4 = ["הֲרֵי", "זֶה", "גֵּט", "בָּטֵל"]) ∧
    (valid4252 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 6 = ["עַד", "שֶׁיֹּאמַר", "לַסּוֹפֵר", "כְּתוֹב", "וְלָעֵדִים", "חֲתוֹמוּ."]) ∧
    (valid4252 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MustTellScribeAndWitnesses
