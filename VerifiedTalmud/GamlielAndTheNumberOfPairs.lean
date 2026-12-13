import VerifiedTalmud.Catalog
/-! 10:1:1. For loose old pairs of tefillin in ordinary conditions, take Rabban Gamliel’s allowance as a capacity of two pairs. The minimum number of trips saves exactly one trip per two complete pairs compared with taking one pair at a time. A proposed trip budget meets this minimum precisely when twice the budget covers the number of pairs. Bundles and danger have separate instructions. -/
namespace Talmud.GamlielAndTheNumberOfPairs
open Catalog

def words : List String := ["משנה:", "הַמּוֹצֵיא", "תְפִילִּין", "מַכְנִיסָן", "זוּג", "זוּג.", "רַבָּן", "גַּמְלִיאֵל", "אוֹמֵר", "שְׁנַיִם", "שְׁנַיִם.", "בַּמֶה", "דְבָרִים", "אֲמוּרִים", "בַּיְשָׁנוֹת", "אֲבָל", "בַּחֲדָשׁוֹת", "פָּטוּר.", "מְצָאָן", "צְבָתִים", "אוֹ", "כְרִיכוֹת", "מַחְשִׁיךְ", "עֲלֵיהֶן", "וּמְבִיאָן.", "וּבַסָּכָּנָה", "מְכַסָּן", "וְהוֹלֵךְ", "לוֹ:"]

def trips (n : Nat) := (n+1)/2

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 6).take 2 = ["רַבָּן", "גַּמְלִיאֵל"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 3).take 3 = ["מַכְנִיסָן", "זוּג", "זוּג."] ∧
     (words.drop 6).take 5 = ["רַבָּן", "גַּמְלִיאֵל", "אוֹמֵר", "שְׁנַיִם", "שְׁנַיִם."] ∧
     (words.drop 11).take 4 = ["בַּמֶה", "דְבָרִים", "אֲמוּרִים", "בַּיְשָׁנוֹת"]) ∧
    (trips n + n/2 = n) := by
  refine ⟨by decide, ?_⟩
  unfold trips
  omega

theorem consequence (n t : Nat) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 4).take 2 = ["זוּג", "זוּג."] ∧
     (words.drop 9).take 2 = ["שְׁנַיִם", "שְׁנַיִם."] ∧
     (words.drop 18).take 7 = ["מְצָאָן", "צְבָתִים", "אוֹ", "כְרִיכוֹת", "מַחְשִׁיךְ", "עֲלֵיהֶן", "וּמְבִיאָן."]) ∧
    (trips n ≤ t ↔ n ≤ 2*t) := by
  refine ⟨by decide, ?_⟩
  unfold trips
  omega

end Talmud.GamlielAndTheNumberOfPairs
