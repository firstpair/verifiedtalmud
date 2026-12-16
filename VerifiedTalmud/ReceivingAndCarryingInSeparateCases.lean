import VerifiedTalmud.Catalog
/-! 4:6:6. Model the question as testing whether a receiver is also a carrier. A counterexample to that inference need not determine the underlying acquisition dispute. Use a receiver who cannot carry and a carrier who cannot receive. This models the logical scope of the reply without assigning either position to the named disputants of the previous paragraph. -/
namespace Talmud.ReceivingAndCarryingInSeparateCases
open Catalog

def words : List String := ["מַתְנִיתָא", "פְלִיגָא", "עַל", "מָאן", "דְּאָמַר", "הָרָאוּי", "לִיטּוֹל", "זָכָה", "דְּתַנֵּינָן", "תֵּן", "גֶּט", "זֶה", "לְאִשְׁתִּי", "שֶׁכֵּן", "רָאוּי", "לְקַבֵּל", "גֶּט", "בִּתּוֹ.", "וּשְׁטָר", "שִׁיחְרוּר", "זֶה", "לְעַבְדִּי", "שֶׁכֵּן", "הוּא", "רָאוּי", "לְקַבֵּל", "שְׁטָר", "שִׁחְרוּרוֹ.", "וְתַנֵּינָן", "הִתְקַבֵּל", "גֶּט", "זֶה", "לְאִשְׁתִּי", "אוֹ", "הוֹלֵךְ", "גֶּט", "זֶה", "לְאִשְׁתִּי", "אִם", "רָצָה", "לְהַחֲזִיר", "לֹא", "יַחֲזִיר.", "וְהָעֶבֶד", "רָאוּי", "הוּא", "לְהוֹלִיךְ", "אֶת", "הִגֶּט.", "פָּתַר", "לָהּ", "לִצְדָדִין."]

abbrev combined1145 (receive carry : Bool) := receive && carry
abbrev separate1145 (ra ca rb cb : Bool) := (ra || rb) && (ca || cb)

theorem textualCase (r c : Bool) :
    ((words.drop 13).take 5 = ["שֶׁכֵּן", "רָאוּי", "לְקַבֵּל", "גֶּט", "בִּתּוֹ."] ∧
     (words.drop 22).take 6 = ["שֶׁכֵּן", "הוּא", "רָאוּי", "לְקַבֵּל", "שְׁטָר", "שִׁחְרוּרוֹ."] ∧
     (words.drop 43).take 6 = ["וְהָעֶבֶד", "רָאוּי", "הוּא", "לְהוֹלִיךְ", "אֶת", "הִגֶּט."]) ∧
    ((r = true ∧ combined1145 r c = false) ↔ r = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

theorem consequence (r c : Bool) :
    ((words.drop 43).take 9 = ["וְהָעֶבֶד", "רָאוּי", "הוּא", "לְהוֹלִיךְ", "אֶת", "הִגֶּט.", "פָּתַר", "לָהּ", "לִצְדָדִין."]) ∧
    (separate1145 r false false c = true ∧ combined1145 r false = false ∧ combined1145 false c = false ↔ r = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

end Talmud.ReceivingAndCarryingInSeparateCases
