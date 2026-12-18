import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 4:5:3. Yehudah ben Abba testifies to the morning offering at four hours after the unexpected substitution of kids and discovery of lambs.
MODEL: Test compatibility of an inclusive hour limit with this one report. Delay is measured from an earlier planned hour, without inferring an actual schedule.
-/
namespace Talmud.FourthHourLamb
open Catalog

def test (v : Person) (planned delay limit : Nat) := v=«rebbi-yehudah-b-abba» ∧ planned+delay=4 ∧ planned+delay≤limit

def attribution3 : List String := ["וּבָטַל", "הַתָּמִיד.", "רִבִּי", "סִימוֹן", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "בִּימֵי", "מַלְכוּת", "יָוָון", "הָיוּ", "מְשַׁלְּשְׁלִין", "לָהֶם", "שְׁתֵּי", "קוּפּוֹת", "שֶׁלְזָהָב", "וְהָיוּ", "מַעֲלִין", "שְׁנֵי", "כְבָשִׂים.", "פַּעַם", "אַחַת", "שִׁילְשְׁלוּ", "לָהֶם", "שְׁתֵּי", "קוּפּוֹת", "שֶׁלְזָהָב", "וְהֶעֱלוּ", "לָהֶן", "שְׁנֵי", "גְדָיִים.", "בְּאוֹתָהּ", "הַשָּׁעָה", "הֵאִיר", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "אֶת", "עֵינֵיהֶם", "וּמָצְאוּ", "שְׁנֵי", "טְלָאִים", "בְּלִישְׁכַּת", "הַטְּלָאִים.", "עַל", "אוֹתָהּ", "הַשָּׁעָה", "הֵעִיד", "רִבִּי", "יְהוּדָה", "בֶּן", "אַבָּא", "עַל", "תָּמִיד", "שֶׁלְשַׁחַר", "שֶׁקָּרַב", "בְּאַרְבַּע", "שָׁעוֹת.", "וְאָמַר", "רִבִּי", "לֵוִי.", "אַף", "בִּימֵי", "מַלְכוּת", "הָרִשְׁעָה", "הַזֹּאת", "הָיוּ", "מְשַׁלְּשְׁלִין", "לָהֶן", "שְׁתֵּי", "קוּפּוֹת", "שֶׁלְזָהָב", "וְהָיוּ", "מַעֲלִין", "לָהֶן", "שְׁנֵי", "גְדָיִים.", "וּבַסּוֹף", "שִׁילְשְׁלוּ", "לָהֶם", "שְׁתֵּי", "קוּפּוֹת", "שֶׁלְזָהָב", "וְהֶעֱלוּ", "לָהֶם", "שְׁנֵי", "חֲזִירִים.", "לֹא", "הִסְפִּיקוּ", "לְהַגִּיעַ", "לְמַחֲצִית", "הַחוֹמָה", "עַד", "(שֶׁנָּתַץ)", "[שֶׁנָּעַץ]", "הַחֲזִיר", "וְקָפַץ", "מֵאֶרֶץ", "יִשְׂרָאֵל", "אַרְבָּעִים", "פַּרְסָה.", "בְּאוֹתָהּ", "הַשָּׁעָה", "גָרְמוּ", "הָעֲווֹנוֹת", "וּבָטַל", "הַתָּמִיד", "וְחָרַב", "הַבַּיִת."]

def participant (p : Person) : Bool :=
  if p = «rabbi-simon» then decide ((attribution3.drop 2).take 2 = ["רִבִּי", "סִימוֹן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution3.drop 5).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."]) else
  if p = «rabbi-levi» then decide ((attribution3.drop 61).take 2 = ["רִבִּי", "לֵוִי."]) else
  false

theorem criterion (p l : Nat) :
    (participant «rabbi-simon» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-levi» = true) ∧
    ((∃ d, test «rebbi-yehudah-b-abba» p d l) ↔ p≤4 ∧ 4≤l) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨d,_,h,k⟩
    omega
  · intro h
    exact ⟨4-p,rfl,by omega⟩

theorem boundary (p q d e l : Nat) (h : test «rebbi-yehudah-b-abba» p d l) (k : test «rebbi-yehudah-b-abba» q e l) :
    (participant «rabbi-simon» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-levi» = true) ∧
    (p<q ↔ e<d) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.FourthHourLamb
