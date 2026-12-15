import VerifiedTalmud.Catalog
/-! 5:5:4. Associate the sojourner with the Hebrew slave and locate the first disclaimer. The subject and context change to the proselyte and interest. The wording of uncertainty repeats. -/
namespace Talmud.RabbiTwoUnclearDesignations
open Catalog

def words : List String := ["וְלוֹוִין", "מֵהֶן", "וּמַלְוִין", "אוֹתָן", "בְּרִיבִּית", "כול׳.", "רִבִּי", "אוֹמֵר.", "תּוֹשָׁב", "הָאָמוּר", "בְּעֶבֶד", "עִבְרִי", "אֵינִי", "יוֹדֵעַ", "מַה", "טִיבוֹ.", "גֵּר", "צֶדֶק", "הָאָמוּר", "בְּרִיבִּית", "אֵינִי", "יוֹדֵעַ", "מַה", "טִיבוֹ."]

abbrev uncertainty := ["אֵינִי","יוֹדֵעַ","מַה","טִיבוֹ."]
abbrev contexts := [(words.drop 8).take 4, (words.drop 16).take 4]

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 6).take 1 = ["רִבִּי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 8).take 8 = ["תּוֹשָׁב", "הָאָמוּר", "בְּעֶבֶד", "עִבְרִי", "אֵינִי", "יוֹדֵעַ", "מַה", "טִיבוֹ."]) ∧
    (contexts.head? = some ["תּוֹשָׁב","הָאָמוּר","בְּעֶבֶד","עִבְרִי"] ∧ (words.drop 12).take 4 = uncertainty) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 16).take 8 = ["גֵּר", "צֶדֶק", "הָאָמוּר", "בְּרִיבִּית", "אֵינִי", "יוֹדֵעַ", "מַה", "טִיבוֹ."]) ∧
    (contexts.getLast? = some ["גֵּר","צֶדֶק","הָאָמוּר","בְּרִיבִּית"] ∧ words.drop 20 = uncertainty) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiTwoUnclearDesignations
