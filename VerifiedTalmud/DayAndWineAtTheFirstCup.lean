import VerifiedTalmud.Catalog
/-! 10:2:1. On the first cup the House of Shammai leads with the day that brought about the cup. Each schedule has exactly two entries. The House of Hillel starts with wine. Greater frequency is one of the reasons offered. Exchanging schools reverses the whole sequence, preserving both blessings. -/
namespace Talmud.DayAndWineAtTheFirstCup
open Catalog

def words : List String := ["משנה:", "מָזְגוּ", "לוֹ", "כוֹס", "רִאשׁוֹן", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "מְבָרֵךְ", "עַל", "הַיּוֹם", "וְאַחַר", "כָּךְ", "מְבָרֵךְ", "עַל", "הַיַּיִן.", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "מְבָרֵךְ", "עַל", "הַיַּיִן", "וְאַחַר", "כָּךְ", "מְבָרֵךְ", "עַל", "הַיּוֹם:"]

def context10s2p2 : List String := ["הלכה:", "מַה", "טַעַמְהוֹן", "דְּבֵית", "שַׁמַּי.", "שֶׁקְּדוּשַּׁת", "הַיּוֹם", "גָּרְמָה", "לַיַּיִן", "שֶׁיָּבוֹא.", "וּכְבָר", "נִתְחַיֵיב", "בִּקְדּוּשַּׁת", "הַיּוֹם", "עַד", "שֶׁלֹּא", "בָא", "הַיַּיִן.", "מַה", "טַעַמְהוֹן", "דְּבֵית", "הִלֵּל.", "שֶׁהַיַּיִן", "גּוֹרֵם", "לִקְדּוּשַּׁת", "הַיּוֹם", "שֶׁתֵּיאָמֵר.", "דָּבָר", "אַחֵר.", "הַיַּיִן", "תָּדִיר", "וֹקְדוּשָּׁה", "אֵינָהּ", "תְּדִירָה."]
inductive Blessing where
  | day | wine
  deriving DecidableEq
def order (shammai : Bool) :=
  if shammai then [Blessing.day,.wine] else [.wine,.day]

theorem textualCase (s : Bool) :
    ((words.drop 5).take 11 = ["בֵּית", "שַׁמַּאי", "אוֹמְרִים", "מְבָרֵךְ", "עַל", "הַיּוֹם", "וְאַחַר", "כָּךְ", "מְבָרֵךְ", "עַל", "הַיַּיִן."]) ∧
    (((context10s2p2.drop 5).take 5 = ["שֶׁקְּדוּשַּׁת", "הַיּוֹם", "גָּרְמָה", "לַיַּיִן", "שֶׁיָּבוֹא."]) ∧ ((order s).length = 2 ∧ ((order s).head? = some .day ↔ s = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 16).take 11 = ["וּבֵית", "הִלֵּל", "אוֹמְרִים", "מְבָרֵךְ", "עַל", "הַיַּיִן", "וְאַחַר", "כָּךְ", "מְבָרֵךְ", "עַל", "הַיּוֹם:"]) ∧
    (((context10s2p2.drop 29).take 5 = ["הַיַּיִן", "תָּדִיר", "וֹקְדוּשָּׁה", "אֵינָהּ", "תְּדִירָה."]) ∧ (order (!s) = (order s).reverse ∧ order s ≠ order (!s))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DayAndWineAtTheFirstCup
