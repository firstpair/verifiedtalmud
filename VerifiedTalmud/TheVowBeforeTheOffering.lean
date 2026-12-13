import VerifiedTalmud.Catalog
/-! 2:9:3. The teaching of Rabbi Ḥiyya distinguishes the vow preceding the offering from the converse. Neither strict order holds precisely at simultaneous designation. If a personal vow predates an offering designated before the later period, the earlier date alone satisfies the precedence condition raised against Rabbi Yoḥanan. -/
namespace Talmud.TheVowBeforeTheOffering
open Catalog

def words : List String := ["שִׁמְעוֹן", "בַּר", "אַבָּא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "נִיטְמָא", "בִנְזִירוּת", "בְּנוֹ", "וְהִתְרוּ", "בוֹ", "מִשּׁוּם", "נְזִירוּתוֹ", "לוֹקֶה.", "הִפְרִישׁ", "קָרְבְּנוֹתָיו", "קָדְשׁוּ.", "לֹא", "חָשִׁין", "לְהָדָא", "דְתַנֵּי", "רִבִּי", "חִיָיה.", "קָרְבָּנוֹ", "לַיי", "עַל", "נִזְרוֹ.", "שֶׁיִּקְדּוֹם", "נִזְרוֹ", "לְקָרְבָּנוֹ.", "לֹא", "שֶׁיִּקְדּוֹם", "קָרְבָּנוֹ", "לְנִזְרוֹ."]

def prior (vow offering : Nat) := vow < offering

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-chiyya» then decide ((words.drop 21).take 2 = ["רִבִּי", "חִיָיה."]) else
  false

theorem textualCase (v o : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 27).take 7 = ["שֶׁיִּקְדּוֹם", "נִזְרוֹ", "לְקָרְבָּנוֹ.", "לֹא", "שֶׁיִּקְדּוֹם", "קָרְבָּנוֹ", "לְנִזְרוֹ."]) ∧
    ((¬ prior v o ∧ ¬ prior o v) ↔ v = o) := by
  refine ⟨by decide, ?_⟩
  unfold prior
  omega

theorem consequence (v o later : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 14).take 3 = ["הִפְרִישׁ", "קָרְבְּנוֹתָיו", "קָדְשׁוּ."] ∧
     (words.drop 27).take 3 = ["שֶׁיִּקְדּוֹם", "נִזְרוֹ", "לְקָרְבָּנוֹ."]) ∧
    (v < o → o ≤ later → prior v o ∧ ¬ prior later o) := by
  refine ⟨by decide, ?_⟩
  unfold prior
  omega

end Talmud.TheVowBeforeTheOffering
