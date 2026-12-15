import VerifiedTalmud.Catalog
/-! 1:3:2. Modes are numbered 0 money, 1 contract, 2 possession. The verse “to be possessed as inheritance” brackets slaves with land. Like land, by the three modes money, contract and possession, and by no other mode in this list. -/
namespace Talmud.SlaveAcquiredLikeLand
open Catalog

def words : List String := ["הלכה:", "עֶבֶד", "כְּנַעֲנִי", "נִקְנֶה", "בְּכֶסֶף", "כול׳.", "כְּתִיב", "וְהִתְנַחַלְתֶּם", "אוֹתָם", "לִבְנֵיכֶם", "אַחֲרֵיכֶם", "לָרֶשֶׁת", "אֲחוּזָּה.", "הִקִּישׁ", "עֲבָדִים", "לַאֲחוּזָּה.", "מָה", "אֲחוּזָּה", "נִקְנֵית", "בְּכֶסֶף", "וּבִשְׁטָר", "וּבַחֲזָקָה.", "אַף", "עֶבֶד", "כְּנַעֲנִי", "נִקְנֶה", "בְּכֶסֶף", "וּבִשְׁטָר", "וּבַחֲזָקָה."]

abbrev acquiresLand (mode : Nat) : Bool := mode < 3
abbrev acquiresSlave (mode : Nat) : Bool := acquiresLand mode

theorem textualCase  :
    ((words.drop 13).take 2 = ["הִקִּישׁ", "עֲבָדִים"]) ∧
    (acquiresSlave 2 = acquiresLand 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Nat) :
    ((words.drop 22).take 6 = ["אַף", "עֶבֶד", "כְּנַעֲנִי", "נִקְנֶה", "בְּכֶסֶף", "וּבִשְׁטָר"]) ∧
    (acquiresSlave m = true ↔ m < 3) := by
  refine ⟨by decide, ?_⟩
  simp [acquiresSlave, acquiresLand]

end Talmud.SlaveAcquiredLikeLand
