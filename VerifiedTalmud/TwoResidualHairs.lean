import VerifiedTalmud.Catalog
/-! 6:3:6. Measuring each remaining hair in units of the stated length, at a total of two the two proposed tests separate exactly when one unit is cut. For an arbitrary initial length, leaving and removing at least one unit requires an initial length of at least two. Neither proposed test is adopted as a ruling. -/
namespace Talmud.TwoResidualHairs
open Catalog

def words : List String := ["רִבִּי", "יִרְמְיָה", "בָּעֵי.", "וְגִילַּח", "אֶת", "כּוּלּוֹ", "וְשִׁיֵיר", "בּוֹ", "שְׁתֵּי", "שְׂעָרוֹת", "וְהָיָה", "בָהֶן", "כְּדֵי", "לָכוּף", "רֹאשׁוֹ", "לְעִיקָּרוֹ", "שְׁתֵּי", "פְעָמִים", "וְגִלַּח", "מֵהֶם", "פַּעַם", "אַחַת.", "מֵאַחַר", "שֶׁגִּילַּח", "כְּדֵי", "סֵימָן", "יָצָא", "אוֹ", "מֵאַחַר", "שֶׁשִּׁיֵיר", "כְּדֵי", "סֵימָן", "לֹא", "יָצָא."]

def byCut (n : Nat) := 1 ≤ n
def byRemainder (total n : Nat) := total - n < 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 0).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 16).take 6 = ["שְׁתֵּי", "פְעָמִים", "וְגִלַּח", "מֵהֶם", "פַּעַם", "אַחַת."] ∧
     (words.drop 22).take 12 = ["מֵאַחַר", "שֶׁגִּילַּח", "כְּדֵי", "סֵימָן", "יָצָא", "אוֹ", "מֵאַחַר", "שֶׁשִּׁיֵיר", "כְּדֵי", "סֵימָן", "לֹא", "יָצָא."]) ∧
    ((byCut n ∧ ¬byRemainder 2 n) ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold byCut byRemainder
  omega

theorem consequence (n t : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 10).take 8 = ["וְהָיָה", "בָהֶן", "כְּדֵי", "לָכוּף", "רֹאשׁוֹ", "לְעִיקָּרוֹ", "שְׁתֵּי", "פְעָמִים"] ∧
     (words.drop 28).take 6 = ["מֵאַחַר", "שֶׁשִּׁיֵיר", "כְּדֵי", "סֵימָן", "לֹא", "יָצָא."]) ∧
    (byCut n → ¬byRemainder t n → 2 ≤ t) := by
  refine ⟨by decide, ?_⟩
  unfold byCut byRemainder
  omega

end Talmud.TwoResidualHairs
