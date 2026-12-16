import VerifiedTalmud.Catalog
/-! 9:15:3–4. With golden crescents fixed, the decorated sheets are contrasted with papyrus ropes, which admit any hanging. The model compares these examples alone. The discussion moves from the wedding hangings to a lexical explanation of erus. -/
namespace Talmud.PapyrusRopesAndTheWeddingHangings
open Catalog

def paragraph3 : List String := ["אֵילּוּ", "הֵן", "חוּפּוֹת", "חֲתָנִים.", "סַדִּינִים", "מְצוּיָירִין", "וְסַהֲרוֹנֵי", "זָהָב", "תְּלוּיִין", "בָּהֶם.", "תַּנֵּי.", "אֲבָל", "עוֹשֶׂה", "הוּא", "אפיפיירות", "וְתוֹלֶה", "בָהֶן", "כָּל", "מִין", "שֶׁיִּרְצֶה."]
def paragraph4 : List String := ["מַתְנִיתָא.", "וְעַל", "הָאִירוּס.", "רְסִיסָה."]

def words : List String := paragraph3 ++ paragraph4
abbrev exception513 (papyrus _gold : Bool) := papyrus
abbrev gloss513 := ("erus","resisa")

theorem textualCase (g : Bool) :
    ((words.drop 4).take 6 = ["סַדִּינִים", "מְצוּיָירִין", "וְסַהֲרוֹנֵי", "זָהָב", "תְּלוּיִין", "בָּהֶם."] ∧
     (words.drop 11).take 9 = ["אֲבָל", "עוֹשֶׂה", "הוּא", "אפיפיירות", "וְתוֹלֶה", "בָהֶן", "כָּל", "מִין", "שֶׁיִּרְצֶה."]) ∧
    (exception513 true g = true ∧ exception513 false true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    ((words.drop 21).take 3 = ["וְעַל", "הָאִירוּס.", "רְסִיסָה."]) ∧
    (gloss513.1 = "erus" ∧ gloss513.2 = "resisa") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PapyrusRopesAndTheWeddingHangings
