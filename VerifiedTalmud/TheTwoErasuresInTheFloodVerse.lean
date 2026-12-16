import VerifiedTalmud.Catalog
/-! 10:3:2. The gloss assigns the first clause to this world. The second erasure is read as exclusion in the future, extending the interpretation beyond the first temporal phrase. -/
namespace Talmud.TheTwoErasuresInTheFloodVerse
open Catalog

def words : List String := ["הלכה:", "דּוֹר", "הַמַּבּוּל", "אֵין", "לָהֶם", "חֵלֶק", "לָעוֹלָם", "הַבָּא.", "וְאֵינָן", "רוֹאִין", "לְעָתִיד", "לָבוֹא.", "מַה", "טַעַם.", "וַיִּמַח", "אֶת", "כָּל", "הַיְקוּם", "בָּעוֹלָם", "הַזֶּה.", "וַיִּמָּחוּ", "מִן", "הָאָרֶץ", "לְעָתִיד", "לָבוֹא."]

abbrev future418 := (words.drop 10).take 2

theorem textualCase  :
    ((words.drop 14).take 6 = ["וַיִּמַח", "אֶת", "כָּל", "הַיְקוּם", "בָּעוֹלָם", "הַזֶּה."]) ∧
    ((words.drop 18).take 2 = ["בָּעוֹלָם","הַזֶּה."]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 5 = ["וַיִּמָּחוּ", "מִן", "הָאָרֶץ", "לְעָתִיד", "לָבוֹא."]) ∧
    (words.drop 23 = future418 ∧ future418 = ["לְעָתִיד","לָבוֹא."]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoErasuresInTheFloodVerse
