import VerifiedTalmud.Catalog
/-! 1:2:28. Three were approved (dragging his father’s bones, smashing the bronze serpent, hiding the book of remedies); the rest were not. The flags mark dragging Ahaz’s bones on a bier of ropes, smashing the bronze serpent and hiding the book of remedies; Ahaz is not checked because the text calls him only “his father”. -/
namespace Talmud.HezekiahsSixDeeds
open Catalog

def words : List String := ["שִׁשָּׁה", "דְבָרִים", "עָשָׂה", "חִזְקִיָּהוּ.", "עַל", "שְׁלֹשָׁה", "הוֹדוּ", "לֹו", "וְעַל", "שְׁלֹשָׁה", "לֹא", "הוֹדוּ", "לוֹ.", "גִּירֵר", "עַצְמוֹת", "אָבִיו", "עַל", "מִיטַּת", "חֲבָלִים", "וְכִיתֵּת", "נְחַשׁ", "הַנְּחוֹשֶׁת", "וְגָנַז", "טַבֶּלָּה", "שֶׁלְּרְפוּאוֹת.", "וְהוֹדוּ", "לֹו.", "סָתַם", "מֵי", "גִיחוֹן", "הָעֶלְיוֹן", "וְקִיצֵּץ", "דַּלְתּוֹת", "הַהֵיכָל", "וְעִיבֵּר", "נִיסָן", "בְּנִיסָן.", "וְלֹא", "הוֹדוּ", "לוֹ."]

abbrev approved (bones serpent book : Bool) : Nat := (if bones then 1 else 0) + (if serpent then 1 else 0) + (if book then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «hezekiah» then decide ((words.drop 3).take 1 = ["חִזְקִיָּהוּ."]) else
  false

theorem textualCase (agreed disagreed : Nat) :
    (inPassage «hezekiah» = true ∧
     (words.drop 0).take 3 = ["שִׁשָּׁה", "דְבָרִים", "עָשָׂה"]) ∧
    (agreed = 3 → agreed + disagreed = 6 → disagreed = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «hezekiah» = true ∧
     (words.drop 19).take 3 = ["וְכִיתֵּת", "נְחַשׁ", "הַנְּחוֹשֶׁת"]) ∧
    (approved true true true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HezekiahsSixDeeds
