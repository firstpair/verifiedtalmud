import VerifiedTalmud.Catalog
/-! 6:1:13. Read the closing analogy to firstborn donkeys as a comparison on whether the payment is already designated. Keep the three examples distinct. This comparison concerns designation alone and leaves the eventual recipient open. -/
namespace Talmud.SpecifiedTithesAndOutstandingRestitution
open Catalog

def words : List String := ["לֹא", "הִסְפִּיקָה", "לְשַׁלֵּם", "עַד", "שֶׁנִּתְגָּרְשָׁה.", "אִיתָא", "חֲמִי", "אִילּוּ", "הָיָה", "לָהּ", "כַּמָּה", "מַעְשְׂרוֹת", "שֶׁמָּא", "אֵינָן", "שֶׁלָּהּ.", "תַּמָּן", "מַעְשְׂרוֹת", "מְסוּיָימִין", "בְרַם", "הָכָא", "תְּרוּמָה", "אֵינָהּ", "מְסוּיֶימֶת.", "מַה", "דָמֵי", "לָהּ", "פִּיטְרֵי", "חֲמוֹרוֹת."]

inductive Due1834 where | tithes | restitution | donkey deriving DecidableEq
abbrev specified1834 : Due1834 → Bool | .tithes => true | _ => false
abbrev comparable1834 (x y : Due1834) := specified1834 x == specified1834 y

theorem textualCase (x : Due1834) :
    ((words.drop 15).take 8 = ["תַּמָּן", "מַעְשְׂרוֹת", "מְסוּיָימִין", "בְרַם", "הָכָא", "תְּרוּמָה", "אֵינָהּ", "מְסוּיֶימֶת."] ∧
     (words.drop 23).take 5 = ["מַה", "דָמֵי", "לָהּ", "פִּיטְרֵי", "חֲמוֹרוֹת."]) ∧
    ((x ≠ .restitution ∧ comparable1834 x .restitution = true) ↔ x = .donkey) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (x : Due1834) :
    ((words.drop 0).take 5 = ["לֹא", "הִסְפִּיקָה", "לְשַׁלֵּם", "עַד", "שֶׁנִּתְגָּרְשָׁה."] ∧
     (words.drop 15).take 8 = ["תַּמָּן", "מַעְשְׂרוֹת", "מְסוּיָימִין", "בְרַם", "הָכָא", "תְּרוּמָה", "אֵינָהּ", "מְסוּיֶימֶת."]) ∧
    (comparable1834 x .tithes = true ↔ x = .tithes) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.SpecifiedTithesAndOutstandingRestitution
