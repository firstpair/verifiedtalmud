import VerifiedTalmud.Catalog
/-! 6:1:3. Compare the first two sequences by clause position. The labels describe readings of the text and make no judgment about permissible conduct. Restrict the comparison to the first two sequences and distinguish the two labels even when circumstances overlap. -/
namespace Talmud.ParallelReadingsOfTheTwoParties
open Catalog

def words : List String := ["יְבָמָהּ", "יָבוֹא", "עָלֶיהָ", "לְדַעְתּוֹ.", "וּלְקָחָהּ", "לוֹ", "לְאִשָּׁה", "שֶׁלֹּא", "לְדַעְתּוֹ.", "וְיִבְּמָהּ", "אֲפִילוּ", "עַל", "כּוֹרְחוֹ.", "יְבָמָהּ", "יָבֹא", "עָלֶיהָ", "לְדַעְתָּהּ.", "וּלְקָחָהּ", "לוֹ", "לְאִשָּׁה", "שֶׁלֹּא", "לְדַעְתָּהּ.", "וְיִבְּמָהּ", "אֲפִילוּ", "עַל", "כּוֹרְחָהּ.", "יְבָמָהּ", "יָבֹא", "עָלֶיהָ", "כְּדַרְכָּהּ.", "וּלְקָחָהּ", "לוֹ", "לְאִשָּׁה", "שֶׁלֹּא", "כְּדַרְכָּהּ.", "וְיִבְּמָהּ", "אֲפִילוּ", "מִן", "הַצַּד.", "יְבָמָהּ", "יָבֹא", "עָלֶיהָ", "בִּיאָה", "גְמוּרָה.", "וּלְקָחָהּ", "לוֹ", "לְאִשָּׁה", "בִּיאָה", "שֶׁאֵינָהּ", "גְּמוּרָה.", "וְיִבְּמָהּ", "אֲפִילוּ", "בְּהֶעֱרָיָיה."]

inductive Clause1845 where | first | second | third deriving DecidableEq
inductive Reading1845 where | aware | unaware | compelled deriving DecidableEq
abbrev sense1845 : Bool → Clause1845 → Reading1845
  | true, .first => .aware | true, .second => .unaware | true, .third => .compelled
  | false, .first => .aware | false, .second => .unaware | false, .third => .compelled

theorem textualCase (a b : Clause1845) :
    ((words.drop 0).take 4 = ["יְבָמָהּ", "יָבוֹא", "עָלֶיהָ", "לְדַעְתּוֹ."] ∧
     (words.drop 4).take 5 = ["וּלְקָחָהּ", "לוֹ", "לְאִשָּׁה", "שֶׁלֹּא", "לְדַעְתּוֹ."] ∧
     (words.drop 9).take 4 = ["וְיִבְּמָהּ", "אֲפִילוּ", "עַל", "כּוֹרְחוֹ."] ∧
     (words.drop 13).take 4 = ["יְבָמָהּ", "יָבֹא", "עָלֶיהָ", "לְדַעְתָּהּ."] ∧
     (words.drop 17).take 5 = ["וּלְקָחָהּ", "לוֹ", "לְאִשָּׁה", "שֶׁלֹּא", "לְדַעְתָּהּ."] ∧
     (words.drop 22).take 4 = ["וְיִבְּמָהּ", "אֲפִילוּ", "עַל", "כּוֹרְחָהּ."]) ∧
    (sense1845 true a = sense1845 false b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (p : Bool) (a b : Clause1845) :
    ((words.drop 7).take 6 = ["שֶׁלֹּא", "לְדַעְתּוֹ.", "וְיִבְּמָהּ", "אֲפִילוּ", "עַל", "כּוֹרְחוֹ."] ∧
     (words.drop 20).take 6 = ["שֶׁלֹּא", "לְדַעְתָּהּ.", "וְיִבְּמָהּ", "אֲפִילוּ", "עַל", "כּוֹרְחָהּ."]) ∧
    ((sense1845 p a = .unaware ∧ sense1845 p b = .compelled) ↔ a = .second ∧ b = .third) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> cases b <;> decide

end Talmud.ParallelReadingsOfTheTwoParties
