import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 5a:10–11. Rav Adda son of Rav Yitzḥak challenges the distinction between birds and meal offerings. Admissibility is not enough to show that a prohibition was set aside. It also needs a prohibition that would otherwise apply. Rav Adda bar Ahava explains Reish Lakish by distinguishing an earlier day from an earlier hour of the same day. Use equal 24-slot days for the comparison. The rule here concerns fitness for the altar. -/
namespace Talmud.TheOmerAndTimeWithinADay
open Catalog

def paragraph10 : List String := ["ואם", "איתא", "במנחות", "נמי", "משכחת", "לה", "דהותרו", "מכלל", "איסורן", "בקודש", "ומאי", "ניהו", "מנחת", "העומר"]
def paragraph11 : List String := ["כיון", "דאין", "מחוסר", "זמן", "לבו", "ביום", "לאו", "איסורא", "הוא"]

def words : List String := paragraph10 ++ paragraph11
def context5ap5 : List String := ["אמר", "רב", "אדא", "בר", "אהבה", "קסבר", "ר\"ל", "אין", "מחוסר", "זמן", "לבו", "ביום"]
def context5ap6 : List String := ["מתיב", "רב", "אדא", "בריה", "דרב", "יצחק", "יש", "בעופות", "שאין", "במנחות", "יש", "במנחות", "שאין", "בעופות", "יש", "בעופות", "שהעופות", "באין", "בנדבת", "שנים", "(אבל", "מנחות", "נפש", "כתיבא)"]
def context5ap8 : List String := ["והותרו", "מכלל", "איסורן", "בקודש", "משא\"כ", "במנחות"]
def beforeDay (now permitted : Nat) := now / 24 < permitted / 24
def dispensation (forbidden accepted : Prop) := forbidden ∧ accepted
def inPassage (p : Person) : Bool :=
  if p = «rav-adda-bar-ahava-unspecified» then decide ((context5ap5.drop 1).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context5ap5.drop 6).take 1 = ["ר\"ל"]) else
  if p = «rav-adda-b-rav-yitzhak» then decide ((context5ap6.drop 1).take 5 = ["רב", "אדא", "בריה", "דרב", "יצחק"]) else
  false

theorem textualCase (blocked accepted : Prop) :
    (inPassage «rav-adda-b-rav-yitzhak» = true ∧
     (words.drop 2).take 8 = ["במנחות", "נמי", "משכחת", "לה", "דהותרו", "מכלל", "איסורן", "בקודש"] ∧
     (words.drop 12).take 2 = ["מנחת", "העומר"]) ∧
    (((context5ap8.drop 0).take 6 = ["והותרו", "מכלל", "איסורן", "בקודש", "משא\"כ", "במנחות"]) ∧ (accepted → (dispensation blocked accepted ↔ blocked))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  intro h
  exact ⟨And.left, fun hb => ⟨hb, h⟩⟩

theorem consequence (a b d : Nat) :
    (inPassage «rav-adda-bar-ahava-unspecified» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 14).take 9 = ["כיון", "דאין", "מחוסר", "זמן", "לבו", "ביום", "לאו", "איסורא", "הוא"]) ∧
    (((context5ap8.drop 0).take 6 = ["והותרו", "מכלל", "איסורן", "בקודש", "משא\"כ", "במנחות"]) ∧ (a < b → b < 24 → ¬ beforeDay (24*d+a) (24*d+b) ∧ beforeDay (24*d+a) (24*(d+1)))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold beforeDay
  omega

end Talmud.TheOmerAndTimeWithinADay
