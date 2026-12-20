import VerifiedTalmud.Catalog
/-! 6:4:5, 6:4:6. Distinguish permission for a caravan, a court stipulation for the drivers, and specific remission for a partner. Each exception is local to its example. Assign known amounts to their owners and the remaining amounts to public needs. Reclassification preserves the total and reduces the public allocation by just the newly traceable sum. -/
namespace Talmud.JointRecoveryAndRestitution
open Catalog

def paragraph5 : List String := ["שְׁיָירָא", "שֶׁנָּפַל", "עָלֶיהָ", "גַיִיס", "וְעָמַד", "אֶחָד", "מֵהֶן", "וְהִצִּיל", "מִיָּדָן", "הִצִּיל", "לָאֶמְצַע.", "וְאִם", "נָתְנוּ", "לוֹ", "רְשׁוּת", "הִצִּיל", "לְעַצְמוֹ.", "חֲמָרִין", "שֶׁנָּפְלוּ", "עֲלֵיהֶן", "לִיסְטִין", "וְעָמַד", "אֶחָד", "מֵהֶן", "וְהִצִּיל", "הִצִּיל", "לָאֶמְצַע.", "וְאִם", "הִתְנָה", "עִמָּם", "בְּבֵית", "דִּין", "הִצִּיל", "לְעַצְמוֹ.", "הַשּׁוּתָפִין", "שֶׁמָּחֲלוּ", "לָהֶן", "מוּכְסִין", "מָחֲלוּ", "לָאֶמְצַע.", "וְאִם", "אָמְרוּ.", "לְשֵׁם", "פְּלוֹנִי", "מָחַלְנוּ.", "מַה", "שֶׁמָּחֲלוּ", "מָחֲלוּ", "לוֹ."]
def paragraph6 : List String := ["הַגַּבָּאִין", "וְהַמּוּכְסִין", "תְּשׁוּבָתָן", "קָשָׁה.", "הֲרֵי", "אֵילּוּ", "מַחֲזִירִין", "לְמִי", "שֶׁמַּכִּירִין.", "וּלְמִי", "שֶׁאֵין", "מַכִּירִין", "יַעֲשׂוּ", "מֵהֶן", "צוֹרְכֵי", "צִיבּוּר."]
def words : List String := paragraph5 ++ paragraph6

inductive GroupCase where
  | caravan | drivers | partners
  deriving DecidableEq
def personal (consent inCourt specified : Bool) : GroupCase → Bool
  | .caravan => consent
  | .drivers => inCourt
  | .partners => specified
def allocate (identified rest : Nat) := (identified, rest)

theorem threeExceptions (a b c : Bool) :
    ((words.drop 11).take 6 = ["וְאִם", "נָתְנוּ", "לוֹ", "רְשׁוּת", "הִצִּיל", "לְעַצְמוֹ."] ∧
     (words.drop 27).take 7 = ["וְאִם", "הִתְנָה", "עִמָּם", "בְּבֵית", "דִּין", "הִצִּיל", "לְעַצְמוֹ."] ∧
     (words.drop 42).take 7 = ["לְשֵׁם", "פְּלוֹנִי", "מָחַלְנוּ.", "מַה", "שֶׁמָּחֲלוּ", "מָחֲלוּ", "לוֹ."]) ∧
    ((personal a b c .caravan = true ∧ personal a b c .drivers = true ∧ personal a b c .partners = true) ↔ a = true ∧ b = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem identification (a k r : Nat) :
    ((words.drop 55).take 3 = ["מַחֲזִירִין", "לְמִי", "שֶׁמַּכִּירִין."] ∧
     (words.drop 58).take 7 = ["וּלְמִי", "שֶׁאֵין", "מַכִּירִין", "יַעֲשׂוּ", "מֵהֶן", "צוֹרְכֵי", "צִיבּוּר."]) ∧
    (k ≤ r → (allocate (a+k) (r-k)).1 + (allocate (a+k) (r-k)).2 = a+r ∧ (allocate a r).2 - (allocate (a+k) (r-k)).2 = k) := by
  refine ⟨by decide, ?_⟩
  simp [allocate] <;> omega

end Talmud.JointRecoveryAndRestitution
