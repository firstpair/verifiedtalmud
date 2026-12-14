import VerifiedTalmud.Catalog
/-! 5:5:4. One toward the sun and one toward the Temple. He identifies the two with the same pair of bowings. -/
namespace Talmud.BowingToSunAndTemple
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "חִיָיה", "בַּר", "בָּא.", "וְהֵמָּה", "מִשְׁתַּחֲוִים", "אֵין", "כְּתִיב", "כָּאן", "אֶלָּא", "וְהֵמָּה", "מִשְׁתַּחֲוִיתֶם.", "שֶׁהָיוּ", "מִשְׁתַּחֲוִים", "לַחַמָּה", "וּמִשְׁתַּחֲוִים", "לַהֵיכָל.", "אָמַר", "רִבִּי", "אַבָּא", "בַּר", "כַּהֲנָא.", "כִּי", "שְׁתַּיִם", "רָעוֹת", "עָשָׂה", "עַמִּי.", "וְכִי", "שְׁתַּיִם", "רָעוֹת", "עָשָׂה", "עַמִּי.", "הָא", "וִותְרָה", "לְאֶלֶף.", "אֶלָּא", "שֶׁהָיוּ", "מִשְׁתַּחֲוִים", "לַחַמָּה", "וּמִשְׁתַּחֲוִים", "לַהֵיכָל."]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 1).take 4 = ["רִבִּי", "חִיָיה", "בַּר", "בָּא."]) else
  if p = «rebbi-abba-b-kahana» then decide ((words.drop 19).take 4 = ["רִבִּי", "אַבָּא", "בַּר", "כַּהֲנָא."]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rebbi-abba-b-kahana» = true ∧
     (words.drop 13).take 5 = ["שֶׁהָיוּ", "מִשְׁתַּחֲוִים", "לַחַמָּה", "וּמִשְׁתַּחֲוִים", "לַהֵיכָל."]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (e : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rebbi-abba-b-kahana» = true ∧
     (words.drop 23).take 5 = ["כִּי", "שְׁתַּיִם", "רָעוֹת", "עָשָׂה", "עַמִּי."]) ∧
    (e = 2 → e = 1 + 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BowingToSunAndTemple
