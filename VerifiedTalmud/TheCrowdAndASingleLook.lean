import VerifiedTalmud.Catalog
/-! 3:8:2. Model a single view by an unspecified capacity. A crowd exceeding it can pass successively without fitting into one view. Interpret the reported 120 myriads arithmetically. The narrative gives a crowd count and no measured viewing capacity. -/
namespace Talmud.TheCrowdAndASingleLook
open Catalog

def words : List String := ["הלכה:", "שְׁבוּעַת", "שָׁוְא", "חַיָיבִין", "עַל", "זְדוֹנָהּ", "מַכּוֹת", "כול׳.", "תַּמָּן", "תַּנִּינָן.", "אִם", "לֹא", "רָאִיתִי", "בַדֶּרֶךְ", "זֶה", "כְּעוֹלֵי", "מִצְרַיִם.", "אֶיפשַׁר", "שֶׁלֹּא", "עָבַר", "בָּהּ", "כְּעוֹלֵי", "מִצְרַיִם.", "אֶלָּא", "כִי", "נָן", "קַיָימִין", "בִּרְאִיָיה", "אַחַת.", "וְהָא", "דִּוֹקְלֵיטִיאָנוּס", "כַּד", "נְחַת", "תַּמָּן", "נְחַת", "עִימֵּיהּ", "ק״כ", "רִיבְוָון.", "אֶלָּא", "כִי", "נָן", "קַיָימִין", "בִּרְאִיָיה", "אַחַת."]

abbrev total (myriads : Nat) := myriads * 10000
abbrev singleView (capacity crowd : Nat) := crowd ≤ capacity

def inPassage (p : Person) : Bool :=
  if p = «diocletian» then decide ((words.drop 30).take 1 = ["דִּוֹקְלֵיטִיאָנוּס"]) else
  false

theorem textualCase (n k : Nat) :
    (inPassage «diocletian» = true ∧
     (words.drop 17).take 6 = ["אֶיפשַׁר", "שֶׁלֹּא", "עָבַר", "בָּהּ", "כְּעוֹלֵי", "מִצְרַיִם."] ∧
     (words.drop 23).take 6 = ["אֶלָּא", "כִי", "נָן", "קַיָימִין", "בִּרְאִיָיה", "אַחַת."]) ∧
    (¬ singleView n (n+k+1)) := by
  refine ⟨by decide, ?_⟩
  unfold singleView
  omega

theorem consequence (n : Nat) :
    (inPassage «diocletian» = true ∧
     (words.drop 29).take 9 = ["וְהָא", "דִּוֹקְלֵיטִיאָנוּס", "כַּד", "נְחַת", "תַּמָּן", "נְחַת", "עִימֵּיהּ", "ק״כ", "רִיבְוָון."] ∧
     (words.drop 38).take 6 = ["אֶלָּא", "כִי", "נָן", "קַיָימִין", "בִּרְאִיָיה", "אַחַת."]) ∧
    (total 120 = 1200000 ∧ (singleView n (total 120) ↔ 1200000 ≤ n)) := by
  refine ⟨by decide, ?_⟩
  simp [total,singleView]

end Talmud.TheCrowdAndASingleLook
