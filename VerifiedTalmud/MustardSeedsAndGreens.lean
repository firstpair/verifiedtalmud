import VerifiedTalmud.Catalog
/-! 9:1:6. Read the question after Judah’s mustard ruling in paragraph 5 as testing the implication from permission of seeds to permission of greens. Do not assume the premise. Compare the forward inference with its converse. Permission for the greens alone leaves the seeds undecided. -/
namespace Talmud.MustardSeedsAndGreens
open Catalog

def words : List String := ["עַד", "כְּדוֹן", "יַרְקוֹ", "זַרְעוֹ", "אֵיפְשַׁר", "מֵימַר", "זַרְעוֹ", "מוּתָּר", "יַרְקוֹ", "לֹא", "כָּל", "שֶׁכֵּן."]

def context9s1p5 : List String := ["מַהוּ", "שֶׁיְּהוּ", "אֲסוּרִין", "מִשּׁוּם", "סְפִחִין", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "סְפִחֵי", "חַרְדָּל", "מוּתָּרִין", "שֶׁלֹּא", "נֶחְשְׁדוּ", "עֲלֵיהֶן", "עוֹבְרֵי", "עֲבֵירָה.", "לֹא", "אָמְרוּ", "אֶלָּא", "שֶׁלֹּא", "נֶחְשְׁדוּ", "עֲלֵיהֶן", "עוֹבְרֵי", "עֲבֵירָה", "וְאֵלּוּ", "הוֹאִיל", "וְלֹא", "נֶחְשְׁדוּ", "עֲלֵיהֶן", "עוֹבְרֵי", "עֲבֵירָה", "יְהוּ", "מוּתָּרִין."]
abbrev inference1818 (seed greens : Prop) := seed → greens
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context9s1p5.drop 8).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  false

theorem textualCase (s g : Prop) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 6 = ["זַרְעוֹ", "מוּתָּר", "יַרְקוֹ", "לֹא", "כָּל", "שֶׁכֵּן."]) ∧
    (¬ inference1818 s g ↔ s ∧ ¬g) := by
  refine ⟨by decide, ?_⟩
  unfold inference1818; grind

theorem consequence (s g : Prop) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 4 = ["עַד", "כְּדוֹן", "יַרְקוֹ", "זַרְעוֹ"] ∧
     (words.drop 4).take 8 = ["אֵיפְשַׁר", "מֵימַר", "זַרְעוֹ", "מוּתָּר", "יַרְקוֹ", "לֹא", "כָּל", "שֶׁכֵּן."]) ∧
    ((inference1818 s g ∧ ¬ inference1818 g s) ↔ g ∧ ¬s) := by
  refine ⟨by decide, ?_⟩
  unfold inference1818; grind

end Talmud.MustardSeedsAndGreens
