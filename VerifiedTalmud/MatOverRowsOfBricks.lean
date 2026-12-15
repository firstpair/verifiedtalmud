import VerifiedTalmud.Catalog
/-! 4:2:3. The first flag marks spreading a mat, the second that it lies over rows of bricks; that is permitted. Rav Jeremiah and Rav are left unnamed: which catalog Rav Jeremiah is meant is not settled, and Rav’s name is followed by a full stop. Over rows of bricks; the second flag marks that the mat lies over bricks. -/
namespace Talmud.MatOverRowsOfBricks
open Catalog

def words : List String := ["רַב", "יִרְמְיָה", "בְשֵׁם", "רַב.", "פּוֹרְשִׂין", "מַחֲצֶלֶת", "עַל", "גַּבֵּי", "שַׁיָיפוֹת", "שֶׁלְלְבֵינִים", "בַּשַּׁבָּת."]

abbrev permitted (mat overBricks : Bool) : Bool := mat && overBricks

theorem textualCase (b : Bool) :
    ((words.drop 4).take 5 = ["פּוֹרְשִׂין", "מַחֲצֶלֶת", "עַל", "גַּבֵּי", "שַׁיָיפוֹת"]) ∧
    (permitted true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (m : Bool) :
    ((words.drop 6).take 4 = ["עַל", "גַּבֵּי", "שַׁיָיפוֹת", "שֶׁלְלְבֵינִים"]) ∧
    (permitted m true = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MatOverRowsOfBricks
