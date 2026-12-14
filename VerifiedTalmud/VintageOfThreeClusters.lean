import VerifiedTalmud.Catalog
/-! 7:6:3–4. Let each of the three clusters yield the same amount, and call their total the quarter. The verse is written to prevent that inference. The first flag marks that the verse is written. -/
namespace Talmud.VintageOfThreeClusters
open Catalog

def paragraph3 : List String := ["וְכַמָּה", "הוּא", "בָּצִיר", "דְּבֵית", "שִׁילָא", "אָמְרֵי", "שְׁלֹשָׁה", "אֶשְׁכּוֹלוֹת", "שֶׁהֵן", "עוֹשִׂין", "רְבִיעַ."]
def paragraph4 : List String := ["וְהָא", "רִבִּי", "עֲקִיבָה", "מְקַיֵים", "תְּרֵי", "קְרָאֵי.", "וּמָה", "דְרִבִּי", "לִיעֶזֶר", "וְכַרְמְךָ", "לֹא", "תְעוֹלֵל", "שֶׁלֹּא", "תֹאמַר", "הוֹאִיל", "וְאֵין", "לָעֲנִיִים", "בְּעוֹלֵלוֹת", "קוֹדֶם", "לְבָצִיר", "יִזְכֶּה", "בָהֶן", "בַּעַל", "הַבַּיִת", "לְפוּם", "כֵּן", "צָרִיךְ", "מֵימַר", "וְכַרְמְךָ", "לֹא", "תְעוֹלֵל."]

def words : List String := paragraph3 ++ paragraph4
abbrev ownerKeeps (verseWritten beforeVintage : Bool) := !verseWritten && beforeVintage

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 13).take 1 = ["עֲקִיבָה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 19).take 1 = ["לִיעֶזֶר"]) else
  false

theorem textualCase (each quarter : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 5 = ["שְׁלֹשָׁה", "אֶשְׁכּוֹלוֹת", "שֶׁהֵן", "עוֹשִׂין", "רְבִיעַ."]) ∧
    (each + each + each = quarter → quarter = 3 * each) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 31).take 4 = ["יִזְכֶּה", "בָהֶן", "בַּעַל", "הַבַּיִת"]) ∧
    (ownerKeeps true b = false ∧ (ownerKeeps false b = true ↔ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.VintageOfThreeClusters
