import VerifiedTalmud.Catalog
/-! 4:12:3. Under the response to the second question before Rabbi Zeira, assume both rights existed beforehand. Waiver separates the two claims. Only once waiver is known does the surviving right in this two-holder model identify a child’s claim. -/
namespace Talmud.WidowWaiverSeparateClaims
open Catalog

def words : List String := ["וְאַתְּ", "תְּהֵא", "יָתְבָא", "בְּבֵיתִי.", "רָבִין", "בַּר", "חִיָיה", "בְּעָא", "קוֹמֵי", "רִבִּי", "זְעִירָא.", "בָּא", "עָלֶיהָ", "עוֹדָהּ", "בְּבֵית", "אָבִיהָ.", "מֵעַכְשָׁיו", "נִתְקַיְימוּ", "בָהּ", "תְּנָאֵי", "כְּתוּבָּה", "אוֹ", "אֵינָהּ", "אֶלָּא", "דֶּרֶךְ", "נִישּׂוּאִין.", "רִבִּי", "בּוּן", "בַּר", "חִיָיה", "בְּעָא", "קוֹמֵי", "רִבִּי", "זְעִירָא.", "מָחֲלָה", "לוֹ", "עַל", "כְּתוּבָּתָהּ", "מָהוּ.", "זְכוּתָהּ", "אָבְדָה", "זְכוּת", "בָּנֶיהָ", "לֹא", "אָבְדָה."]

def keeps (waives child : Bool) := child || !waives

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 9).take 2 = ["רִבִּי", "זְעִירָא."]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 34).take 5 = ["מָחֲלָה", "לוֹ", "עַל", "כְּתוּבָּתָהּ", "מָהוּ."] ∧
     (words.drop 39).take 6 = ["זְכוּתָהּ", "אָבְדָה", "זְכוּת", "בָּנֶיהָ", "לֹא", "אָבְדָה."]) ∧
    (keeps w false ≠ keeps w true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (child : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 39).take 2 = ["זְכוּתָהּ", "אָבְדָה"] ∧
     (words.drop 41).take 4 = ["זְכוּת", "בָּנֶיהָ", "לֹא", "אָבְדָה."]) ∧
    (keeps true child = true ↔ child = true) := by
  refine ⟨by decide, ?_⟩
  cases child <;> decide

end Talmud.WidowWaiverSeparateClaims
