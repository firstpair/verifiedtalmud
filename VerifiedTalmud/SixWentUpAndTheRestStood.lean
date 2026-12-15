import VerifiedTalmud.Catalog
/-! 1:4:3. It was stated that six went up and the rest stood around them with swords and lances; of n students, six were upstairs and n − 6 stood around them. Rebbi Joshua from Ono stated that the students of the House of Shammai stood downstairs and were killing the students of the House of Hillel; the flag marks his statement. -/
namespace Talmud.SixWentUpAndTheRestStood
open Catalog

def words : List String := ["תַּנָּא", "רִבִּי", "יְהוֹשֻׁעַ", "אוֹנָיָיא.", "תַּלְמִידֵי", "בֵית", "שַׁמַּי", "עָמְדוּ", "לָהֶן", "מִלְּמַטָּה", "וְהָיוּ", "הוֹרְגִין", "בְּתַלְמִידֵי", "בֵית", "הִלֵּל.", "תַּנֵּי.", "שִׁשָּׁה", "מֵהֶן", "עָלוּ", "וְהַשְּׁאָר", "עָמְדוּ", "עֲלֵיהֶן", "בַּחֲרָבוֹת", "וּבִרְמָחִים."]

abbrev upstairs : Nat := 6
abbrev reportedBy (p : Person) (s : Bool) : Bool := decide (p = «rebbi-joshua-from-ono») && s

def inPassage (p : Person) : Bool :=
  if p = «rebbi-joshua-from-ono» then decide ((words.drop 1).take 3 = ["רִבִּי", "יְהוֹשֻׁעַ", "אוֹנָיָיא."]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rebbi-joshua-from-ono» = true ∧
     (words.drop 16).take 8 = ["שִׁשָּׁה", "מֵהֶן", "עָלוּ", "וְהַשְּׁאָר", "עָמְדוּ", "עֲלֵיהֶן", "בַּחֲרָבוֹת", "וּבִרְמָחִים."]) ∧
    (6 ≤ n → upstairs + (n - upstairs) = n ∧ upstairs = 6) := by
  refine ⟨by decide, ?_⟩
  unfold upstairs
  omega

theorem consequence (s : Bool) :
    (inPassage «rebbi-joshua-from-ono» = true ∧
     (words.drop 4).take 6 = ["תַּלְמִידֵי", "בֵית", "שַׁמַּי", "עָמְדוּ", "לָהֶן", "מִלְּמַטָּה"]) ∧
    (reportedBy «rebbi-joshua-from-ono» s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SixWentUpAndTheRestStood
