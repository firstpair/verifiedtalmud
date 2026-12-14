import VerifiedTalmud.Catalog
/-! 6:5:4. The flag marks intercourse intended for marriage. Betrothal by intercourse is for the sake of marriage. -/
namespace Talmud.NotForMarriage
open Catalog

def words : List String := ["מְתִיבִין", "לְרִבִּי", "יוּדָה.", "הַגַּע", "עַצְמָךְ", "שֶׁהָיְתָה", "עֲקָרָה", "וְאֵין", "סוֹפָהּ", "לֵילֵד.", "הַגָּע", "עַצְמָךְ", "שֶׁהָיְתָה", "זְקֵינָה.", "תַּנֵּי.", "רִבִּי", "לָעְזָר", "אוֹמֵר.", "אַף", "הַפָּנוּי", "הַבָּא", "עַל", "הַפְּנוּיָה", "שֶׁלֹּא", "לְשׁוּם", "אִישּׁוּת", "הֲרֵי", "זוֹ", "בְעִילַת", "זְנוּת.", "אָמַר", "רִבִּי", "בָּא", "בַּר", "מָמָל.", "הָדָא", "אָמְרָה.", "כֹּהֵן", "גָּדוֹל", "שֶׁקִּידֵּשׁ", "אִשָּׁה", "בִבְעִילָה", "אֵינוֹ", "כְבָא", "עַל", "הַבְּעוּלָה."]

abbrev licentious (forMarriage : Bool) := !forMarriage

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 32).take 3 = ["בָּא", "בַּר", "מָמָל."]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 23).take 7 = ["שֶׁלֹּא", "לְשׁוּם", "אִישּׁוּת", "הֲרֵי", "זוֹ", "בְעִילַת", "זְנוּת."]) ∧
    (licentious m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 37).take 9 = ["כֹּהֵן", "גָּדוֹל", "שֶׁקִּידֵּשׁ", "אִשָּׁה", "בִבְעִילָה", "אֵינוֹ", "כְבָא", "עַל", "הַבְּעוּלָה."]) ∧
    (licentious m = false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.NotForMarriage
