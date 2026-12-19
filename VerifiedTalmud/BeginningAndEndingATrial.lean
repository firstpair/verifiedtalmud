import VerifiedTalmud.Catalog
import VerifiedTalmud.MistakenNightCourt
/-! 4:5:1. Both trials begin by day under the prescribed procedure. Only a civil case begun by day may conclude after nightfall. In Rav Shmuel bar Rav Yitzḥak’s account take d regular cases and one mistaken night hearing. The number of effective decisions can exceed the number that met the opening requirement. -/
namespace Talmud.BeginningAndEndingATrial
open Catalog

def words : List String := ["משנה:", "דִּינֵי", "מָמוֹנוֹת", "דָּנִין", "בַּיּוֹם", "וְגוֹמְרִין", "בַּלַּיְלָה", "וְדִינֵי", "נְפָשׁוֹת", "דָּנִין", "בַּיּוֹם", "וְגוֹמְרִין", "בַּיּוֹם."]

def context4s5p2 : List String := ["הלכה:", "דִּינֵי", "מָמוֹנוֹת", "דָּנִין", "בַּיּוֹם", "כול׳.", "מְנָלָן.", "וְשָׁפְטוּ", "אֶת", "הָעָם", "בְּכָל", "עֵת.", "וְאִית", "קְרִי", "לְשֶׁעָבַר.", "אָמַר", "רַב", "שְׁמואֵל", "בַּר", "רַב", "יִצְחָק.", "כֵּינִי", "מַתְנִיתָא.", "שֶׁאִם", "טָעוּ", "וְדָנוּ", "בַלַּיְלָה", "שֶׁדִּינָם", "דִּין.", "תַּלְמוּד", "לוֹמַר", "וְשָׁפְטוּ", "אֶת", "הָעָם", "בְּכָל", "עֵת.", "אָמַר.", "הָא", "אֲמִירָה."]
def proper (civil startDay endDay : Bool) := startDay && (civil || endDay)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-yitzhak» then decide ((context4s5p2.drop 15).take 6 = ["אָמַר", "רַב", "שְׁמואֵל", "בַּר", "רַב", "יִצְחָק."]) else
  false

theorem textualCase (civil : Bool) :
    ((words.drop 1).take 6 = ["דִּינֵי", "מָמוֹנוֹת", "דָּנִין", "בַּיּוֹם", "וְגוֹמְרִין", "בַּלַּיְלָה"] ∧
     (words.drop 7).take 6 = ["וְדִינֵי", "נְפָשׁוֹת", "דָּנִין", "בַּיּוֹם", "וְגוֹמְרִין", "בַּיּוֹם."]) ∧
    (proper civil true false = civil ∧ proper civil false true = false) := by
  refine ⟨by decide, ?_⟩
  cases civil <;> decide

theorem consequence (d : Nat) :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 1).take 4 = ["דִּינֵי", "מָמוֹנוֹת", "דָּנִין", "בַּיּוֹם"]) ∧
    (proper true false false = false ∧ MistakenNightCourt.test «rabbi-shmuel-b-yitzhak» d 1 d (d+1) ∧ d < d+1) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl, ⟨rfl,rfl,rfl⟩, by omega⟩

end Talmud.BeginningAndEndingATrial
