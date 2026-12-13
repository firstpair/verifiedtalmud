import VerifiedTalmud.Catalog
/-! 1:1:16. The thirty-day window admits questions fifteen through thirty days in advance that fall outside Rabban Shimon ben Gamliel’s two weeks. Each side appeals to a teaching of Moses. The windows have the same end. Extending the two-week window by sixteen days at its beginning gives the thirty-day window. -/
namespace Talmud.StudyBeforeTheFestival
open Catalog

def words : List String := ["שׁוֹאֲלִין", "בְּהִילְכוֹת", "הַפֶּסַח", "בְּפֶסַח.", "הִילְכוֹת", "עֲצֶרֶת", "בָּעֲצֶרֶת.", "הִילְכוֹת", "חַג", "בְּחַג.", "בְּבֵית", "וַועַד", "שׁוֹאֲלִין", "קוֹדֶם", "לִשְׁלֹשִׁים", "יוֹם.", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר.", "שְׁתֵּי", "שַׁבָּתוֹת.", "אַתְיָיא", "דְרִבִּי", "יוֹחָנָן", "כְּרַבָּנִין.", "וְדַחֲבֵרַיָיא", "כְרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "טַעֲמוֹן", "דְּרַבָּנִין.", "שֶׁכֵּן", "מֹשֶׁה", "עוֹמֵד", "בַּפֶּסַח", "רִאשׁוֹן", "וְאוֹמֵר", "לָהֶן", "הִילְכוֹת", "הַפֶּסַח", "הַשֵּׁינִי.", "וְדַחֲבֵרַיָיא", "כְרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל.", "שֶׁכֵּן", "מֹשֶׁה", "עוֹמֵד", "בַּרֹאשׁ", "חוֹדֶשׁ", "וְאוֹמֵר", "לָהֶם", "הִילְכוֹת", "הַפֶּסַח."]

def monthWindow (days : Nat) := days ≤ 30
def weeksWindow (days : Nat) := days ≤ 2 * 7

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 16).take 4 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  if p = «moses» then decide ((words.drop 38).take 1 = ["מֹשֶׁה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «moses» = true ∧
     (words.drop 10).take 6 = ["בְּבֵית", "וַועַד", "שׁוֹאֲלִין", "קוֹדֶם", "לִשְׁלֹשִׁים", "יוֹם."] ∧
     (words.drop 16).take 7 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר.", "שְׁתֵּי", "שַׁבָּתוֹת."]) ∧
    ((monthWindow n ∧ ¬ weeksWindow n) ↔ 15 ≤ n ∧ n ≤ 30) := by
  refine ⟨by decide, ?_⟩
  unfold monthWindow weeksWindow
  omega

theorem consequence (n : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «moses» = true ∧
     (words.drop 37).take 10 = ["שֶׁכֵּן", "מֹשֶׁה", "עוֹמֵד", "בַּפֶּסַח", "רִאשׁוֹן", "וְאוֹמֵר", "לָהֶן", "הִילְכוֹת", "הַפֶּסַח", "הַשֵּׁינִי."] ∧
     (words.drop 52).take 9 = ["שֶׁכֵּן", "מֹשֶׁה", "עוֹמֵד", "בַּרֹאשׁ", "חוֹדֶשׁ", "וְאוֹמֵר", "לָהֶם", "הִילְכוֹת", "הַפֶּסַח."]) ∧
    (monthWindow n ↔ weeksWindow (n - 16)) := by
  refine ⟨by decide, ?_⟩
  unfold monthWindow weeksWindow
  omega

end Talmud.StudyBeforeTheFestival
