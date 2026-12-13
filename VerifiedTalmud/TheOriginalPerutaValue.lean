import VerifiedTalmud.Catalog
/-! 1:1:15. In the discussion following Rabbi Zeira and Rabbi Elazar, an initial-value test still requires payment after a decline exactly when the value crossed below a peruta. If even the original value was below the threshold, a further decline cannot make either valuation reach a peruta. -/
namespace Talmud.TheOriginalPerutaValue
open Catalog

def words : List String := ["רִבִּי", "זְעִירָא", "בְשֵׁם", "רִבִּי", "בָּא", "בַּר", "מָמָל", "הַגּוֹנֵב", "מַעֲשֵׂר", "בְּהֵמָה", "שֶׁלְחֲבֵירוֹ", "אִם", "הָיָה", "קַיָים", "מַחֲזִירוֹ", "לוֹ", "בְעֵינוֹ.", "אֲכָלוֹ", "מַה", "שֶׁאָכַל", "אָכַל.", "רִבִּי", "לָעְזָר", "בְּשֵׁם", "רִבִּי", "מָנָא", "אֵין", "אוֹמֵר", "לוֹ", "שֶׁיִּתֵּן", "מִילְתָא", "אוֹ", "פָּחוֹת", "מִשָּׁוֶה", "פְרוּטָה", "אֵין", "אוֹמֵר", "לוֹ", "שֶׁיִּתֵּן.", "אָמַר", "רִבִּי", "חִינְנָא", "הָדָא", "דְאָתָא", "בְּשֶׁאֵינוֹ", "יָפֶה", "שָׁוֶה", "פְרוּטָה", "מֵעִיקָּרוֹ.", "אֲבָל", "אִם", "הָיָה", "יָפֶה", "שָׁוֶה", "פְרוּטָה", "מֵעִיקָּרוֹ", "אוֹמֵר", "לוֹ", "שֶׁיִּתֵּן."]

def reaches (value unit : Nat) := unit ≤ value

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 21).take 2 = ["רִבִּי", "לָעְזָר"]) else
  false

theorem textualCase (old now p : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 44).take 5 = ["בְּשֶׁאֵינוֹ", "יָפֶה", "שָׁוֶה", "פְרוּטָה", "מֵעִיקָּרוֹ."] ∧
     (words.drop 49).take 10 = ["אֲבָל", "אִם", "הָיָה", "יָפֶה", "שָׁוֶה", "פְרוּטָה", "מֵעִיקָּרוֹ", "אוֹמֵר", "לוֹ", "שֶׁיִּתֵּן."]) ∧
    ((reaches old p ∧ ¬ reaches now p) ↔ now < p ∧ p ≤ old) := by
  refine ⟨by decide, ?_⟩
  unfold reaches
  omega

theorem consequence (old now p : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 32).take 3 = ["פָּחוֹת", "מִשָּׁוֶה", "פְרוּטָה"] ∧
     (words.drop 53).take 3 = ["שָׁוֶה", "פְרוּטָה", "מֵעִיקָּרוֹ"]) ∧
    (now ≤ old → ¬ reaches old p → ¬ reaches now p) := by
  refine ⟨by decide, ?_⟩
  unfold reaches
  omega

end Talmud.TheOriginalPerutaValue
