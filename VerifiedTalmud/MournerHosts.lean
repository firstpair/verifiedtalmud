import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MournerHosts
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 3:1:12.
MODELING: Assume a later host was alive when receiving mourners. Order death times in narrative sequence, without estimating years. -/

def first (p : Person) (yassa : Nat) (hiyya : Nat) := p=«rabbi-chiyya-b-abba» ∧ yassa<hiyya

def nextHost (hiyya : Nat) (samuel : Nat) := hiyya<samuel

def lastHost (p : Person) (samuel : Nat) (zeira : Nat) := p=«rav-zera» ∧ samuel<zeira

def attribution12 : List String := ["כַּד", "דָּמָךְ", "רִבִּי", "יָסָא", "קִבֵּיל", "רִבִּי", "חִיָיא", "בַּר", "וָוה", "אֲבֵילוֹי", "וְאַיְיכְלוּן", "בָּשָׂר", "וְאַשְׁקִיתוּן", "חֲמָר.", "כַּד", "דָּמָךְ", "רִבִּי", "חִיָיא", "בַּר", "אַבָּא", "קִבֵּיל", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק", "אֲבֵילוֹי", "וְאַיְיכְלוּן", "בָּשָׂר", "וְאַשְׁקִיתוּן", "חֲמָר.", "כַּד", "דָּמָךְ", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק", "קִבֵּיל", "רִבִּי", "זְעִירָא", "אֲבֵילוֹי", "וְאַיְיכְלוּן", "טְלוֹפְחִין", "מֵימַר", "כְּמַה", "דְהוּא", "מִנְהָגָא.", "רִבִּי", "זְעִירָא", "מִידָמָךְ", "פָּקֵיד", "וָמַר", "לֹא", "תְקַבְּלוּן", "עָלַי", "יוֹמָא", "הֵן", "אֵבְלָא", "לְמָחָר", "מַזְרְחַיָיא."]

def participant (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((attribution12.drop 2).take 2 = ["רִבִּי", "יָסָא"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((attribution12.drop 20).take 6 = ["קִבֵּיל", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק"]) else
  false

theorem interveningHosts (yassa : Nat) (hiyya : Nat) (samuel : Nat) (zeira : Nat) : (participant «rabbi-assi» = true ∧
     participant «rabbi-shmuel-b-yitzhak» = true) ∧
    (first «rabbi-chiyya-b-abba» yassa hiyya → nextHost hiyya samuel → lastHost «rav-zera» samuel zeira → yassa+3≤zeira) := by
  refine ⟨by decide, ?_⟩
  unfold first nextHost lastHost at *
  grind

theorem shortestChronology (yassa : Nat) (hiyya : Nat) (samuel : Nat) (zeira : Nat) : (participant «rabbi-assi» = true ∧
     participant «rabbi-shmuel-b-yitzhak» = true) ∧
    (first «rabbi-chiyya-b-abba» yassa hiyya → nextHost hiyya samuel → lastHost «rav-zera» samuel zeira → zeira=yassa+3 → hiyya=yassa+1 ∧ samuel=yassa+2) := by
  refine ⟨by decide, ?_⟩
  unfold first nextHost lastHost at *
  grind

end Talmud.MournerHosts
